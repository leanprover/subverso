/-
Copyright (c) 2023-2025 Lean FRO LLC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Author: David Thrane Christiansen
-/
module
import Lean.Widget.InteractiveCode
import Lean.Widget.InteractiveDiagnostic
import Lean.Widget.TaggedText
import Lean.Server.References
import Lean.Util.CollectFVars
import Lean.Util.FoldConsts
import Lean.Elab.Term

public import SubVerso.Compat
public import SubVerso.Highlighting.Highlighted
import SubVerso.Highlighting.Messages
public import SubVerso.Highlighting.Timings
public section

open Lean hiding perhaps (HashMap HashSet)
open Elab
open Lean.Widget (TaggedText)
open Lean.Widget
open Lean.PrettyPrinter (InfoPerPos)
open SubVerso.Compat (HashMap HashSet)
open SubVerso.Highlighting.Timings (Category Counter enter exit)


namespace SubVerso.Highlighting

/--
Maps the references of a command to the canonical representatives of their alias classes.

Commands that use section variables elaborate the variables' binders again, with new free
variables. These binders are recognized by their source ranges, which are the source ranges of
binders in an earlier command. The table gives their alias classes the variable IDs from that
earlier command. Highlighted tokens for these variables have the shared IDs, so the tokens refer
to the same variable in every command.
-/
structure AliasTable where
  representatives : HashMap Lsp.RefIdent Lsp.RefIdent := {}
  /--
  The shared variable IDs of alias classes whose binders have the source ranges of binders in
  earlier commands, indexed by representative. These IDs are already qualified with the scope of
  the earlier command.
  -/
  sharedIds : HashMap Lsp.RefIdent FVarId := {}
  /--
  A prefix for this command's variable IDs, which keeps them apart from other commands' variables.
  -/
  scope : Name := .anonymous

instance : Inhabited AliasTable := ⟨{}⟩

/-- Qualifies a variable ID from this table's command with the table's scope. -/
def AliasTable.scoped (table : AliasTable) (id : FVarId) : FVarId :=
  if table.scope.isAnonymous then id else ⟨table.scope ++ id.name⟩

/-- The shared variable ID of the alias class of `representative`, if it has one. -/
def AliasTable.sharedId? (table : AliasTable) (representative : Lsp.RefIdent) : Option FVarId :=
  table.sharedIds[representative]?

/-- Records `shared` as the shared variable ID of the alias class of `representative`. -/
def AliasTable.share (table : AliasTable) (representative : Lsp.RefIdent) (shared : FVarId) :
    AliasTable :=
  { table with sharedIds := table.sharedIds.insert representative shared }

/--
The variable IDs of the binders in a module's commands, indexed by the binders' source ranges.

Binders in different commands that have the same source range are the same variable. Their
variable ID comes from the first command that has a binder at that range, qualified with that
command's scope.
-/
structure BinderIds where
  ids : HashMap Lsp.Range FVarId := {}

instance : Inhabited BinderIds := ⟨{}⟩

/-- The variable ID of the binders at `range`, if a command has recorded one. -/
def BinderIds.get? (binders : BinderIds) (range : Lsp.Range) : Option FVarId :=
  binders.ids[range]?

/-- Records `id` as the variable ID of the binders at `range`. -/
def BinderIds.insert (binders : BinderIds) (range : Lsp.Range) (id : FVarId) : BinderIds :=
  { binders with ids := binders.ids.insert range id }

/-- The representative of the alias class of `ref`, when the table has one. -/
def AliasTable.get? (table : AliasTable) (ref : Lsp.RefIdent) : Option Lsp.RefIdent :=
  table.representatives[ref]?

/-- Records `representative` as the representative of the alias class of `ref`. -/
def AliasTable.insert (table : AliasTable) (ref representative : Lsp.RefIdent) : AliasTable :=
  { table with representatives := table.representatives.insert ref representative }

/-- The variable ID that highlighted code shows for the free variable `id` of this table's command. -/
def AliasTable.varId [Monad m] [MonadEnv m] (table : AliasTable) (id : FVarId) : m FVarId := do
  let some representative := table.get? (← Compat.mkRefIdentFVar id)
    | return table.scoped id
  return (table.sharedId? representative).getD <|
    Compat.refIdentCase representative (onFVar := table.scoped) (onConst := fun _ => table.scoped id)

/--
The final environment and the alias table for one command.

Free variable IDs are re-used between commands in some Lean versions, so it's important to associate
free variables with their command elaboration context.
-/
structure AliasedEnv where
  /-- The environment after the command finished elaborating. -/
  env : Environment
  aliases : AliasTable := {}

/-- An info tree together with the aliased environment of the command that produced it. -/
structure AliasedInfoTree where
  aliasedEnv : AliasedEnv
  tree : InfoTree

/--
An info node together with its context and the aliased environment of the command that produced it.

In some cases, elaborators record terminfo for definitions of names that aren't in the environment at the time
they add them. For these cases, the final command environment is the lookup site.
-/
structure InfoNode where
  /-- The innermost context that surrounds the node. -/
  ci : ContextInfo
  info : Info
  /-- The aliased environment of the command that produced the node. -/
  aliasedEnv : AliasedEnv

/--
A table that maps source regions to info.

SubVerso has very different access patterns from the language server, and was needing to re-traverse
the info tree in ways that took too much time while finding proof states. This solution
pre-processes it once, saving the info in an easier-to-query form for this use case.
-/
structure InfoTable where
  /--
  All info nodes, indexed by the canonical range of their syntax. Node arrays preserve the order
  produced by `InfoTree.collectNodesBottomUp` (per tree, trees in order):

  * Parents before children

  * Siblings left to right

  This means that range lookups see nodes in the same order as a filtering traversal would.
  -/
  nodesByRange : Compat.HashMap Compat.Syntax.Range (Array InfoNode) := {}

instance : Inhabited InfoTable := ⟨⟨{}⟩⟩

/-- The outermost info node of an info tree, together with its context. -/
def infoTreeRoot? (t : InfoTree) : Option (ContextInfo × Info) :=
  -- Throwing from `preNode` at the root ends the visit before any child is entered.
  let rootErr : Except (ContextInfo × Info) (Option Unit) :=
    t.visitM
      (preNode := fun ci info _ => throw (ci, info))
      (postNode := fun _ _ _ _ => pure ())
  match rootErr with
  | .error root => some root
  | .ok _ => none

/--
The environment of the outermost context of an info tree. For a command's info tree, this is the
environment after the command finished elaborating.
-/
def infoTreeCommandEnv? (t : InfoTree) : Option Environment :=
  (infoTreeRoot? t).map (·.1.env)

def infoTreesCommandEnv? (trees : Array InfoTree) : Option Environment :=
  trees.reverse.findSome? infoTreeCommandEnv?

/-- The syntax of the outermost node of an info tree. For a command's info tree, this is the command. -/
def infoTreeRootSyntax? (t : InfoTree) : Option Syntax :=
  (infoTreeRoot? t).map (·.2.stx)

/-- Indexes every info node of the tree by its syntax's canonical range. -/
partial def InfoTable.indexNodes (t : AliasedInfoTree) (table : InfoTable) : InfoTable :=
  let nodes := t.tree.collectNodesBottomUp fun ci info _ soFar =>
    match info.stx.getRange? (canonicalOnly := true) with
    | some rng => (rng, ci, info) :: soFar
    | none => soFar
  nodes.foldl (init := table) fun tbl (rng, ci, info) =>
    let node : InfoNode := { ci, info, aliasedEnv := t.aliasedEnv }
    let bucket := ((Compat.HashMap.get? tbl.nodesByRange rng).getD #[]).push node
    { tbl with nodesByRange := tbl.nodesByRange.insert rng bucket }

def InfoTable.ofInfoTrees (ts : Array AliasedInfoTree) (init : InfoTable := {}) : InfoTable :=
  ts.foldl (init := init) (fun tbl t => InfoTable.indexNodes t tbl)

/-- All info nodes whose syntax has the given canonical range, in traversal order. -/
def InfoTable.nodesFor (table : InfoTable) (rng : Compat.Syntax.Range) : Array InfoNode :=
  (Compat.HashMap.get? table.nodesByRange rng).getD #[]

def InfoTable.tacticInfo? (stx : Syntax) (table : InfoTable) :
    Option (Array (ContextInfo × TacticInfo × AliasedEnv)) := do
  let rng ← stx.getRange? (canonicalOnly := true)
  pure <| table.nodesFor rng |>.filterMap fun node =>
    match node.info with
    | .ofTacticInfo ti => if ti.stx == stx then some (node.ci, ti, node.aliasedEnv) else none
    | _ => none

/--
Fresh FVarIds created during delaboration (e.g. bound variables in proof state hypothesis types) are
created with this unique prefix so that they don't clash with FVarIDs chosen by delaboration
generally.

When they clashed, it could lead to incorrect highlighting or stack overflows.
-/
def delabNamePrefix : Name := `_subverso_delab

/--
If the name generator in `ci` is not one with the prefix `delabNamePrefix`, then it is replaced by
one that does have that prefix.
-/
def delabContext (ci : ContextInfo) : ContextInfo :=
  if ci.ngen.namePrefix == delabNamePrefix then ci
  else { ci with ngen := { namePrefix := delabNamePrefix } }

/-- A hash of the pretty-printing context of `ci`: its options, namespace, and open declarations. -/
def ppContextHash (ci : ContextInfo) : UInt64 :=
  mixHash (hash (toString ci.options)) <|
    mixHash (hash ci.currNamespace) (hash (toString ci.openDecls))

/--
Removes the unique indices that Lean adds to repeated variables.

`Foo.x_2` becomes `Foo.x`, `x_1` becomes `x`. `x5`, `x_`, and `x_1a` are returned unmodified.
-/
def unsuffixName : Name → Name
  | .str p s =>
    let beforeDigits := Compat.String.dropRightWhile s Char.isDigit
    if beforeDigits.length == s.length || !beforeDigits.endsWith "_" then .str p s
    else
      let base := Compat.String.dropRight beforeDigits 1
      if base.isEmpty then p else .str p base
  | n => n

/--
Information about local names that's used for goal rendering and caching.

It's used to compute the local rendering of the name (which takes shadowing into account), the type
of a name (for hovers), and locals that might shadow constants.
-/
structure NameContext where
  lctx : LocalContext
  types : HashMap FVarId Expr
  /--
  The local names grouped by their unsuffixed base form, so `x`, `x_1`, and `x_12` are in the same
  bucket.
  -/
  byUnsuffix : HashMap Name NameSet
  /--
  Local names grouped by their first component, used to check whether a local binding shadows a
  constant.
  -/
  byFirstComponent : HashMap Name NameSet

namespace NameContext

/--
Constructs a name context from a Lean local context and metavariable context.
-/
def ofLocalContext (lctx : LocalContext) (mctx : MetavarContext) : NameContext := Id.run do
  let mut types : HashMap FVarId Expr := {}
  let mut byRoot : HashMap Name NameSet := {}
  let mut byHead : HashMap Name NameSet := {}
  for d in lctx do
    let ty := if d.type.hasMVar then (instantiateMVarsCore mctx d.type).1 else d.type
    types := types.insert d.fvarId ty
    let root := unsuffixName d.userName
    byRoot := byRoot.insert root ((byRoot.getD root {}).insert d.userName)
    let head := d.userName.getRoot
    byHead := byHead.insert head ((byHead.getD head {}).insert d.userName)
  return { lctx := lctx, types := types, byUnsuffix := byRoot, byFirstComponent := byHead }

/--
How to render `x` in this goal.
-/
def userName? (ctx : NameContext) (x : FVarId) : Option Name :=
  (ctx.lctx.find? x).map (·.userName)

/-- The locals that could collide with `unsuffixed`. -/
def namesWithRoot (ctx : NameContext) (unsuffixed : Name) : NameSet :=
  ctx.byUnsuffix.getD unsuffixed {}

/-- The locals that have `firstComponent` and could thus interfere with printing a constant. -/
def namesWithFirstComponent (ctx : NameContext) (firstComponent : Name) : NameSet :=
  ctx.byFirstComponent.getD firstComponent {}

/--
The type of `x` in this goal, with metavariables instantiated.
-/
def typeOf? (ctx : NameContext) (x : FVarId) : Option Expr :=
  ctx.types.get? x

def instantiateTypes (ctx : NameContext) (mctx : MetavarContext) : NameContext := Id.run do
  let mut types := ctx.types
  for d in ctx.lctx do
    if d.type.hasMVar then
      types := types.insert d.fvarId (instantiateMVarsCore mctx d.type).1
  return { ctx with types := types }

end NameContext

/--
The names in a term that could affect the way it's printed.
-/
structure NameUses where
  /-- The terms that have been examined already. -/
  seen : HashSet ExprStructEq := {}
  /-- The binders of all terms in `seen`, with and without suffixes. -/
  binders : HashSet Name := {}
  /--
  Every component of every constant name in the term.

  `Nat.succ` is saved as `Nat` and `succ`.
  -/
  constParts : HashSet Name := {}

namespace NameUses

def addBinder (n : Name) (uses : NameUses) : NameUses :=
  let n := if n.isAnonymous then `a else n.eraseMacroScopes
  { uses with binders := uses.binders.insert n |>.insert (unsuffixName n) }

def addConst (c : Name) (uses : NameUses) : NameUses := Id.run do
  let mut constParts := uses.constParts
  for part in c.components do
    constParts := constParts.insert part
  return { uses with constParts := constParts }

partial def add (e : Expr) (uses : NameUses) : NameUses :=
  visit e |>.run uses |>.2
where
  visit (e : Expr) : StateM NameUses Unit := do
    if (← get).seen.contains ⟨e⟩ then return
    modify fun uses => { uses with seen := uses.seen.insert ⟨e⟩ }
    match e with
    | .forallE n t b _ | .lam n t b _ =>
      modify (addBinder n)
      visit t
      visit b
    | .letE n t v b _ =>
      modify (addBinder n)
      visit t
      visit v
      visit b
    | .app f a =>
      visit f
      visit a
    | .mdata _ b => visit b
    | .proj s _ b =>
      modify (addConst s)
      visit b
    | .const .. | .lit .. | .sort .. | .mvar .. | .fvar .. | .bvar .. => pure ()

end NameUses

def sameNames (xs ys : NameSet) : Bool := Id.run do
  for x in xs do
    unless ys.contains x do return false
  for y in ys do
    unless xs.contains y do return false
  return true

/--
A record of a term's rendering dependencies: the things that affect the choice of names shown in the
term.

This is used to determine whether a cached rendering is still valid.
-/
structure TermDeps where
  /-- The names shown for free variables -/
  fvars : Array (FVarId × Option Name)
  /-- Every binder name in the term, combined with the locals that could collide with it. -/
  binderNames : Array (Name × NameSet)
  /--
  Each component of each constant in the term, paired with the locals that could block printing it
  by a short name and require a `_root_` prefix.
  -/
  constNames : Array (Name × NameSet)
  fvarTypes : Array (FVarId × Expr)

namespace TermDeps

/--
Computes the rendering dependencies of `roots` in `ctx`.

For a hypothesis `x : T := e`, `ofExprs` would be called with a three element array that contains
`x`, `T`, and `e` when computing a cache key.
-/
def ofExprs (roots : Array Expr) (ctx : NameContext) : Option TermDeps := do
  let mut exprs := roots
  let mut rootFVars : CollectFVars.State := {}
  for e in roots do
    rootFVars := collectFVars rootFVars e
  for x in rootFVars.fvarIds do
    if let some ty := ctx.typeOf? x then
      unless roots.any (·.equal ty) do
        exprs := exprs.push ty
  let mut fvarState : CollectFVars.State := {}
  let mut uses : NameUses := {}
  for e in exprs do
    fvarState := collectFVars fvarState e
    uses := uses.add e
    for c in e.getUsedConstants do
      uses := uses.addConst c
  let mut fvarTypes := #[]
  for x in fvarState.fvarIds do
    if let some ty := ctx.typeOf? x then
      if ty.hasMVar then failure
      fvarTypes := fvarTypes.push (x, ty)
  return {
    fvars := fvarState.fvarIds.map fun x => (x, ctx.userName? x),
    fvarTypes,
    binderNames := uses.binders.toList.toArray.map fun n => (n, ctx.namesWithRoot n),
    constNames := uses.constParts.toList.toArray.map fun n => (n, ctx.namesWithFirstComponent n)
  }

/-- Computes the rendering dependencies of `e` in `ctx`. -/
def ofExpr (e : Expr) (ctx : NameContext) : Option TermDeps :=
  ofExprs #[e] ctx

/--
Checks whether the recorded dependencies `deps` of a term are valid in `ctx`.

This determines whether a cached rendering can be reused.
-/
def validIn (deps : TermDeps) (ctx : NameContext) : Bool :=
  deps.fvars.all (fun (x, n) => ctx.userName? x == n) &&
    deps.binderNames.all (fun (root, ns) => sameNames (ctx.namesWithRoot root) ns) &&
    deps.constNames.all (fun (head, ns) => sameNames (ctx.namesWithFirstComponent head) ns) &&
    deps.fvarTypes.all fun (x, ty) =>
      match ctx.typeOf? x with
      | some ty' => ty'.equal ty
      | none => false

end TermDeps

/-- The state of a delayed assignment -/
structure DelayedState where
  /-- The variables to abstract over after assignment. -/
  fvars : Array Expr
  /-- The metavariable that holds the body to be assigned. -/
  pending : MVarId
deriving BEq

/-- The state of an MVar, which may or may not be assigned or delayed. -/
structure MVarState where
  mvarId : MVarId
  assignment? : Option Expr
  delayed? : Option DelayedState
deriving BEq

def MVarState.current (mctx : MetavarContext) (m : MVarId) : MVarState where
  mvarId := m
  assignment? := mctx.eAssignment.find? m
  delayed? := mctx.dAssignment.find? m |>.map fun d => {
    fvars := d.fvars, pending := d.mvarIdPending
  }

/-- The state of a level metavariable, which may or may not be assigned. -/
structure LMVarState where
  lmvarId : LMVarId
  assignment? : Option Level
deriving BEq

def LMVarState.current (mctx : MetavarContext) (l : LMVarId) : LMVarState where
  lmvarId := l
  assignment? := mctx.lAssignment.find? l

/-- The rendering dependencies of a metavariable that are tracked. -/
structure MVarDeps where
  exprs : Array MVarState := #[]
  levels : Array LMVarState := #[]

namespace MVarDeps

private structure CollectState where
  seen : HashSet ExprStructEq := {}
  mvars : HashSet MVarId := {}
  levelMVars : HashSet LMVarId := {}
  deps : MVarDeps := {}

private partial def collect (mctx : MetavarContext) (e : Expr) : StateM CollectState Unit :=
  visit e
where
  visit (e : Expr) : StateM CollectState Unit := do
    unless e.hasMVar do return
    if (← get).seen.contains ⟨e⟩ then return
    modify fun s => { s with seen := s.seen.insert ⟨e⟩ }
    match e with
    | .mvar m => visitMVar m
    | .sort u => visitLevel u
    | .const _ us => for u in us do visitLevel u
    | .app f a =>
      visit f
      visit a
    | .forallE _ t b _ | .lam _ t b _ =>
      visit t
      visit b
    | .letE _ t v b _ =>
      visit t
      visit v
      visit b
    | .mdata _ b | .proj _ _ b => visit b
    | .lit .. | .fvar .. | .bvar .. => pure ()
  visitMVar (m : MVarId) : StateM CollectState Unit := do
    if (← get).mvars.contains m then return
    let state := MVarState.current mctx m
    modify fun s => { s with
      mvars := s.mvars.insert m,
      deps := { s.deps with exprs := s.deps.exprs.push state } }
    if let some v := state.assignment? then visit v
    if let some d := state.delayed? then visitMVar d.pending
  visitLevel (u : Level) : StateM CollectState Unit := do
    unless u.hasMVar do return
    match u with
    | .mvar l =>
      if (← get).levelMVars.contains l then return
      let state := LMVarState.current mctx l
      modify fun s => { s with
        levelMVars := s.levelMVars.insert l,
        deps := { s.deps with levels := s.deps.levels.push state } }
      if let some v := state.assignment? then visitLevel v
    | .succ v => visitLevel v
    | .max v w | .imax v w =>
      visitLevel v
      visitLevel w
    | .zero | .param .. => pure ()

def ofLocalContext (lctx : LocalContext) (mctx : MetavarContext) : MVarDeps := Id.run do
  let mut state : CollectState := {}
  for d in lctx do
    if d.type.hasMVar then
      state := (collect mctx d.type).run state |>.2
  return state.deps

def ofGoal (decl : MetavarDecl) (mctx : MetavarContext) : MVarDeps := Id.run do
  let mut state := (collect mctx decl.type).run {} |>.2
  for d in decl.lctx do
    state := (collect mctx d.type).run state |>.2
    if let .ldecl _ _ _ _ value _ _ := d then
      state := (collect mctx value).run state |>.2
  return state.deps

def validIn (deps : MVarDeps) (mctx : MetavarContext) : Bool :=
  deps.exprs.all (fun s => MVarState.current mctx s.mvarId == s) &&
    deps.levels.all fun s => LMVarState.current mctx s.lmvarId == s

end MVarDeps

def sameLocalDecl : Option LocalDecl → Option LocalDecl → Bool
  | none, none => true
  | some (.cdecl _ x n t _ k), some (.cdecl _ x' n' t' _ k') =>
    x == x' && n == n' && t == t' && k == k'
  | some (.ldecl _ x n t v nonDep k), some (.ldecl _ x' n' t' v' nonDep' k') =>
    x == x' && n == n' && t == t' && v == v' && nonDep == nonDep' && k == k'
  | _, _ => false

/-- The cache key used for rendered goals. -/
structure GoalDeps where
  userName : Name
  type : Expr
  locals : Array (Option LocalDecl)
  mvars : MVarDeps

namespace GoalDeps

/-- Gets the cache dependencies of a goal, given its metavariable declaration. -/
def ofDecl (decl : MetavarDecl) (mctx : MetavarContext) : GoalDeps where
  userName := decl.userName
  type := decl.type
  locals := decl.lctx.decls.toArray
  mvars := .ofGoal decl mctx

/-- Checks whether a rendered goal cache key matches a given goal and context. -/
def validIn (deps : GoalDeps) (decl : MetavarDecl) (mctx : MetavarContext) : Bool := Id.run do
  unless decl.userName == deps.userName && decl.type == deps.type do return false
  unless decl.lctx.decls.size == deps.locals.size do return false
  let mut i := 0
  for d in decl.lctx.decls do
    unless sameLocalDecl d deps.locals[i]! do return false
    i := i + 1
  return deps.mvars.validIn mctx

end GoalDeps

/--
A key for cached term renderings. It includes the term and a hash of it's pretty-printing context.
-/
structure TermKey where
  expr : ExprStructEq
  ppCtxHash : UInt64
deriving BEq, Hashable

/--
A cache of rendered items along with their term dependencies. Looking up a key in the cache requires
a name context and returns the first value whose dependency information is satisfied by the context.
-/
structure RenderCache (κ : Type) [BEq κ] [Hashable κ] (α : Type) where
  entries : HashMap κ (Array (TermDeps × α)) := {}

/--
A mapping from terms and pretty-printing contexts to sets of cached rendering, each with a set of
dependencies that must be validated before reusing the cached value.
-/
abbrev TermCache (α : Type) := RenderCache TermKey α

def maxCandidatesPerKey : Nat := 10

namespace RenderCache

variable [BEq κ] [Hashable κ]

def candidateCount (cache : RenderCache κ α) (key : κ) : Nat :=
  (cache.entries.getD key #[]).size

/-- Returns the first cache entry for `key` whose term dependencies are satsified in `ctx`. -/
def get? (cache : RenderCache κ α) (key : κ) (ctx : NameContext) : Option α := do
  let candidates ← cache.entries.get? key
  candidates.findSome? fun (deps, v) => if deps.validIn ctx then some v else none

def insert (cache : RenderCache κ α) (key : κ) (deps : TermDeps) (v : α) : RenderCache κ α :=
  let candidates := cache.entries.getD key #[]
  let candidates :=
    if candidates.size < maxCandidatesPerKey then candidates
    else candidates.extract (candidates.size + 1 - maxCandidatesPerKey) candidates.size
  { entries := cache.entries.insert key (candidates.push (deps, v)) }

end RenderCache

/-- A cache key used for rendered hypotheses. -/
structure HypKey where
  fvarId : FVarId
  type : ExprStructEq
  value : Option ExprStructEq
  ppCtxHash : UInt64
deriving BEq, Hashable

def HypKey.roots (key : HypKey) : Array Expr :=
  match key.value with
  | some value => #[.fvar key.fvarId, key.type.val, value.val]
  | none => #[.fvar key.fvarId, key.type.val]

structure GoalKey where
  goal : MVarId
  ppCtxHash : UInt64
deriving BEq, Hashable

/-- A cache of rendered proof goals. -/
structure GoalCache where
  entries : HashMap GoalKey (Array (GoalDeps × Highlighted.Goal Highlighted)) := {}

namespace GoalCache

def get? (cache : GoalCache) (key : GoalKey) (decl : MetavarDecl) (mctx : MetavarContext) :
    Option (Highlighted.Goal Highlighted) := do
  let candidates ← cache.entries.get? key
  candidates.findSome? fun (deps, goal) => if deps.validIn decl mctx then some goal else none

def insert (cache : GoalCache) (key : GoalKey) (deps : GoalDeps) (goal : Highlighted.Goal Highlighted) :
    GoalCache :=
  let candidates := cache.entries.getD key #[]
  let candidates :=
    if candidates.size < maxCandidatesPerKey then candidates
    else candidates.extract (candidates.size + 1 - maxCandidatesPerKey) candidates.size
  { entries := cache.entries.insert key (candidates.push (deps, goal)) }

end GoalCache

/--
A cache key for rendered constant signatures that tracks the inputs to the rendering process.
-/
structure SigKey where
  /-- The constant -/
  name : Name
  /-- A hash of the current options, namespace, and open decls -/
  ppCtxHash : UInt64
deriving BEq, Hashable

structure SigCache where
  signatures : HashMap SigKey (String × FormatWithInfos × ContextInfo)
  /-- Pretty-printed types of local variable occurrences. -/
  varTypes : TermCache String := {}
  nameContexts : HashMap (UInt64 × List (FVarId × Name × ExprStructEq)) (NameContext × MVarDeps) := {}

instance : EmptyCollection SigCache := ⟨⟨{}, {}, {}⟩⟩

structure Context where
  definitionsPossible : Bool
  includeUnparsed : Bool
  suppressNamespaces : List Name
  /-- Whether to collect `Std.Format` data for reflowable rendering. -/
  collectFormat : Bool := false
  sigCache : IO.Ref SigCache
  timings? : Option (IO.Ref Timings) := none

def Context.noDefinitions (ctxt : Context) : Context := {ctxt with definitionsPossible := false}

/-- Runs `act`, attributing its time usage to category `c`. -/
@[inline]
def withCategory [Monad m] [MonadReaderOf Context m] [MonadLiftT IO m] [MonadExcept ε m]
    (c : Category) (act : m α) : m α := do
  match (← readThe Context).timings? with
  | none => act
  | some ref =>
    let depth ← (enter ref c : IO Nat)
    let r ← tryCatch act fun e => do
      (exit ref depth : IO Unit)
      throw e
    (exit ref depth : IO Unit)
    pure r

/-- Increments the indicated count. -/
@[inline]
def count [Monad m] [MonadReaderOf Context m] [MonadLiftT IO m] (c : Counter) : m Unit := do
  if let some ref := (← readThe Context).timings? then
    (ref.modify (·.bump c) : IO Unit)

partial def Token.Kind.priority : Token.Kind → Nat
  | .var .. => 2
  | .wildcard .. => 2
  | .str .. => 3
  | .const .. => 5
  | .anonCtor .. => 6
  | .option .. => 4
  | .sort .. => 4
  | .moduleName .. => 4
  | .keyword .. => 3
  | .delim .. => 3
  | .levelConst .. | .levelVar .. | .levelOp .. => 4
  | .num .. | .char .. => 3
  | .operator .. | .bracket .. | .separator .. => 1
  | .lineComment | .blockComment | .commentDelim => 1
  | .docComment | .withType .. => 1
  | .unknown => 0

/-- Finds all info nodes whose canonical span matches the given syntax -/
def infoForSyntax (t : InfoTree) (stx : Syntax) : List (ContextInfo × Info) :=
  t.collectNodesBottomUp fun ci info _ soFar =>
    if info.stx.getPos? true == stx.getPos? true &&
       info.stx.getTailPos? true == stx.getTailPos? true then
      (ci, info) :: soFar
    else soFar

-- Find the nodes whose canonical span includes the given syntax
def infoIncludingSyntax (t : InfoTree) (stx : Syntax) : List (ContextInfo × Info) :=
  t.collectNodesBottomUp fun ci info _ soFar =>
    if let some true := do
      let start ← info.stx.getPos? true
      let start' ← stx.getPos? true
      let stop ← info.stx.getTailPos? true
      let stop' ← stx.getTailPos? true
      pure <| start ≤ start' && stop ≥ stop'
    then
      (ci, info) :: soFar
    else soFar

section

private structure State where
  out : Array CodeWithInfos := #[]
  column : Nat := 0

private instance : Std.Format.MonadPrettyFormat (StateM State) where
  -- We avoid a structure instance update, and write these functions using pattern matching because of issue #316
  pushOutput s       :=
    modify fun ⟨out, col⟩ =>
      ⟨out.push (TaggedText.text s), col + s.length⟩
  pushNewline indent :=
    modify fun ⟨out, _⟩ =>
      ⟨out.push (TaggedText.text ("\n".pushn ' ' indent)), indent⟩
  currColumn         := return (← get).column
  startTag _         := return
  endTags _          := return

private abbrev PrettyM := StateM State

def ppCodeWithInfos (e : Expr) : MetaM CodeWithInfos:= do
  let e ← instantiateMVars e
  -- ppExprTagged can thow exceptions when the local context is incorrect, which can sometimes
  -- happen due to tactic internals. In this case we fall back to plain text goal views.
  tryCatch (ppExprTagged e) fun _ => do
      try
        let e ← Meta.ppExpr e
        pure <| .append <| e.prettyM (m := PrettyM) Std.Format.defWidth |>.run {} |>.2.out
      catch
      | _ => pure <| .text e.dbgToString

/--
Pretty prints a term once, returning both code for static highlights and a pretty printer document.
-/
def ppCodeAndFormatWithInfos (e : Expr) : MetaM (CodeWithInfos × FormatWithInfos) := do
  let e ← instantiateMVars e
  let fi ← PrettyPrinter.ppExprWithInfos e
  if pp.raw.get (← getOptions) then
    return (← ppCodeWithInfos e, fi)
  let ctx : ContextInfo := {
    env := ← getEnv
    mctx := ← getMCtx
    options := ← getOptions
    currNamespace := ← getCurrNamespace
    openDecls := ← getOpenDecls
    fileMap := default
    ngen := ← getNGen
  }
  return (← Compat.tagCodeInfos ctx fi.infos (TaggedText.prettyTagged fi.fmt), fi)

end

partial def bestD (sems : Array Token.Kind) (default : Token.Kind) : Token.Kind :=
  if let some m := sems.back? then
    bestD sems.pop <| if m.priority > default.priority then m else default
  else
    default

def fakeToken (meaning : Token.Kind) (tok : String) : Token where
  content := tok
  kind := meaning


namespace UnionFind
structure State (α : Type u) where
  contents : Array (Nat ⊕ (α × Nat)) := {}
  [eq : BEq α]
  [hashable : Hashable α]
  indices : HashMap α Nat := {}

def State.init [BEq α] [Hashable α] : State α := {}

def insert [Monad m] [MonadState (State α) m] [BEq α] [Hashable α] (x : α) : m Nat := do
  if let some i := (← get).indices[x]? then
    pure i
  else
    let i := (← get).contents.size
    modify fun s => {s with
      contents := s.contents.push <| .inr (x, 1),
    }
    modify fun s => {s with
      indices := s.indices.insert x i
    }
    pure i

instance [h1 : Nonempty α] [h2 : Nonempty β] : Nonempty (α × β) :=
  h1.elim fun x =>
    h2.elim fun y =>
      ⟨(x, y)⟩


example [Inhabited α] [Monad m] [MonadState (State α) m] [BEq α] [Hashable α] (_ : α) : Inhabited (m (Nat × α × Nat)) := inferInstance

-- Lifted from find's where block to make sure the Inhabited instance is found
partial def find.loop [Inhabited α] [Monad m] [MonadState (State α) m] (i : Nat) : m (Nat × α × Nat) := do
    -- Instance needed in Lean 4.12 and onwards, where there's Nonempty but not Inhabited instances
    -- for Sum
    let _ : Inhabited (Nat ⊕ α × Nat) := ⟨.inl default⟩
    match (← get).contents[i]?.get! with
    | .inl j => loop j
    | .inr (v, sz) => return (i, v, sz)

def find [Inhabited α] [Monad m] [MonadState (State α) m] [BEq α] [Hashable α] (x : α) : m (Nat × α × Nat) := do
  find.loop <| ← insert x

def equate [Inhabited α] [Monad m] [MonadState (State α) m] [BEq α] [Hashable α] (x y : α) : m Unit := do
  let mut x' ← find x
  let mut y' ← find y
  if x'.fst == y'.fst then return
  if x'.2.2 < y'.2.2 then
    let tmp := x'
    x' := y'
    y' := tmp
  modify fun s => {s with contents := s.contents.set! y'.fst (.inl x'.fst)}
  modify fun s => {s with contents := s.contents.set! x'.fst (.inr (x'.2.1, x'.2.2 + y'.2.2))}

def testSetup : StateT (State String) Id Unit := do
  for x in [0:10] do discard <| insert (toString x)
  for x in [0:10:2] do equate "0" (toString x)

end UnionFind

def getRefs (info : Server.RefInfo) : List Lsp.RefIdent :=
  let defn := info.definition.map getNames |>.getD []
  let more := info.usages.map getNames
  more.foldl (· ++ ·) defn
where
  getNames (ref : Server.Reference) : List Lsp.RefIdent :=
    ref.ident :: ref.aliases.toList

def build (refs : Server.ModuleRefs) : AliasTable := Id.run do
  let st := go refs.toList |>.run .init |>.snd
  let mut aliases : AliasTable := {}
  for (x, _) in st.indices.toList do
    let ((_, y, _), _) := StateT.run (m := Id) (UnionFind.find x) st
    aliases := aliases.insert x y
  aliases
where
  go : List (Lsp.RefIdent × Server.RefInfo) → StateT (UnionFind.State Lsp.RefIdent) Id Unit
    | [] => pure ()
    | (x, info) :: more => do
      for y in getRefs info do UnionFind.equate x y
      go more

/--
Identifies a command by its source position and text. This is used to distinguish its variable IDs.
-/
def commandScope (fileMap : FileMap) (trees : Array InfoTree) : Name := Id.run do
  let some stx := trees.findSome? infoTreeRootSyntax?
    | return .anonymous
  let posHash :=
    if let some pos := stx.getPos? then
      let p := fileMap.toPosition pos
      mixHash (hash p.line) (hash p.column)
    else 0
  let key := mixHash posHash (hash (stx.reprint.getD ""))
  return .num `_cmd key.toNat

/--
Builds the aliased environment of a command from all of the command's info trees.

The environment is `env` when the trees don't contain info nodes. The alias table's scope is the
command's `commandScope`.

The state holds the binders of the earlier commands. Some binders of this command have source
ranges that are already in the state. Their shared IDs are the variable IDs from the state. The
command's other binders are added to the state, qualified with the command's scope.
-/
def AliasedEnv.ofTrees (fileMap : FileMap) (env : Environment) (trees : Array InfoTree) :
    StateM BinderIds AliasedEnv := do
  let refs := Server.findModuleRefs fileMap trees
  let mut aliases := { build refs with scope := commandScope fileMap trees }
  for (ident, info) in refs.toList do
    let some defn := info.definition
      | continue
    let representative := (aliases.get? ident).getD ident
    let some id := Compat.refIdentCase representative (onFVar := some) (onConst := fun _ => none)
      | continue
    match (← get).get? defn.range with
    | some shared => aliases := aliases.share representative shared
    | none => modify (·.insert defn.range (aliases.scoped id))
  return { env := infoTreesCommandEnv? trees |>.getD env, aliases }

/-- Computes a suitable aliased environment for an info tree. -/
def AliasedInfoTree.ofTree (fileMap : FileMap) (env : Environment) (tree : InfoTree) :
    StateM BinderIds AliasedInfoTree := do
  return { tree, aliasedEnv := ← AliasedEnv.ofTrees fileMap env #[tree] }

/--
Gives info trees their own aliased environments, one for each tree.

The trees are taken to be in source order, and each of them is taken to be the only info tree of
its command.
-/
def AliasedInfoTree.ofEachTree (fileMap : FileMap) (env : Environment) (trees : Array InfoTree) :
    Array AliasedInfoTree :=
  Id.run <| (trees.mapM (AliasedInfoTree.ofTree fileMap env)).run' {}

/--
Gives info trees their own aliased environments, one for each tree. Positions that don't have
trees stay `none`.

The trees are taken to be in source order, and each of them is taken to be the only info tree of
its command.
-/
def AliasedInfoTree.ofEachTree? (fileMap : FileMap) (env : Environment)
    (trees : Array (Option InfoTree)) : Array (Option AliasedInfoTree) :=
  Id.run <| (trees.mapM (Option.mapM (AliasedInfoTree.ofTree fileMap env))).run' {}

/--
Removes the unwanted namespaces in question when they occur as prefixes.
-/
partial def stripNamespaces [Monad m] [MonadReaderOf Context m] : FormatWithInfos → m Std.Format
  | ⟨fmt, infos⟩ => do
    match fmt with
    | .text str =>
      -- only rewrite when it's just the name - this is a heuristic that seems to work in practice
      for i in (← read).suppressNamespaces do
        let ns := i.toString ++ "."
        if ns.isPrefixOf str then
          return .text (Compat.String.drop str ns.length)
      pure <| .text str -- only rewrite when tagged
    | .tag x fmt' =>
      if let some i := Compat.InfoPerPos.get? infos x then
        match i, fmt' with
        | .ofTermInfo _, .text str =>
          let mut str := str
          for i in (← read).suppressNamespaces do
            str := str.replace (i.toString ++ ".") ""
          return .text str
        | _, _ => stripNamespaces fmt'
      else stripNamespaces fmt'
    | .group fmt' f => (.group · f) <$> stripNamespaces fmt'
    | .append fmt' fmt'' => .append <$> stripNamespaces fmt' <*> stripNamespaces fmt''
    | .nest n fmt' => .nest n <$> stripNamespaces fmt'
    | .line => pure .line
    | .align b => pure (.align b)
    | .nil => pure .nil


/-- Checks whether an occurrence of a name is in fact the definition of the name -/
def isDefinition [Monad m] [MonadEnv m] [MonadLiftT IO m] [MonadFileMap m] (name : Name) (stx : Syntax) : m Bool := do
  if !((← getEnv).isConstructor name || (← getEnv).isProjectionFn name || stx.getKind == ``Parser.Command.declId || stx.getKind == identKind) then return false
  if let .none := stx.getHeadInfo then return false
  let ranges :=
    if let some r := (← Compat.findDeclarationRangesCore? name) then
      some r
    else (← builtinDeclRanges.get (m := IO)).find? name
  if let some declRanges := ranges then
    let some range ← Compat.getDeclarationRange? stx | return false
    return range == declRanges.range || range == declRanges.selectionRange
  return false

/--
The environment in which to look up the constant `name` for an occurrence recorded in an info node
whose own environment is `nodeEnv`, within a command whose final environment is `commandEnv`.

The command's final environment is preferred. Some constants are recorded in info before they are
added to the environment, and declaration ranges and docstrings are registered as the command ends,
so only the final environment has all of them. Constants that exist only while their command is
elaborated, such as the helpers of an `example`, are found in the node's environment.
-/
def constEnv (nodeEnv commandEnv : Environment) (name : Name) : Environment :=
  if commandEnv.contains name then commandEnv else nodeEnv

def fieldInfoKind [Monad m] [MonadMCtx m] [MonadLiftT IO m] [MonadEnv m]
    (ci : ContextInfo) (fieldInfo : FieldInfo) :
    m Token.Kind := do
  let runMeta {α} (act : MetaM α) : m α := ci.runMetaM fieldInfo.lctx act
  let env := constEnv ci.env (← getEnv) fieldInfo.projName
  let ty ← runMeta
    try
      let valTy ← instantiateMVars (← Meta.inferType fieldInfo.val)
      Meta.ppExpr valTy
    catch
      | _ =>
        try
          withEnv env <| PrettyPrinter.ppSignature fieldInfo.projName <&> (·.fmt)
        catch _ => pure <| .nil
  let tyStr := toString ty
  let docs ← findDocString? env fieldInfo.projName
  return .const fieldInfo.projName tyStr docs false none

def infoExists [Monad m] [MonadLiftT IO m] (table : InfoTable) (trees : Array AliasedInfoTree)
    (stx : Syntax) : m Bool := do
  match stx.getRange? (canonicalOnly := true) with
  | some rng => return !(table.nodesFor rng).isEmpty
  | none =>
    for t in trees do
      for _ in infoForSyntax t.tree stx do
        return true
    return false

open Highlighted in
/--
A frame of the highlighter's output stack, which is a `List Output` with the innermost frame first.
A frame is either an open message span or tactic region, which the code highlighted while it is
open becomes part of, or the code accumulated at that depth.
-/
inductive Output where
  | seq (emitted : Array Highlighted)
  | span (info : Array Highlighted.Message) (startPos : Compat.String.Pos) (endPos : Option Compat.String.Pos)
  | tactics (info : Array (Goal Highlighted)) (startPos : Compat.String.Pos) (endPos : Compat.String.Pos)
deriving Repr

-- Tactic info regions are detected based on the entire syntax of a term or tactic, but the leading
-- whitespace of the first token has not yet been emitted when they are found. The tactic region
-- should start at the first token of its syntax, so we need to detect the leading whitespace
-- situation.
def Output.addText (output : List Output) (text : String) : List Output :=
  if text.isEmpty then output
  else
    match output with
    | [] => [.seq #[.text text]]
    | .seq left :: more =>
      if left.all (·.isEmpty) then
        Output.addText more text
      else
        .seq (left.push (.text text)) :: more
    -- Spans are opened at the start of a token proper, so no need for special handling
    | .span .. :: _ =>
      .seq #[.text text] :: output
    -- Tactics are opened based on syntax, rather than tokens, so here we need to avoid including
    -- their leading whitespace
    | t@(.tactics ..) :: more =>
      t :: Output.addText more text

def Output.add (output : List Output) (hl : Highlighted) : List Output :=
  if let .text txt := hl then
    Output.addText output txt
  else
    match output with
    | [] => [.seq #[hl]]
    | .seq left :: more => .seq (left.push hl) :: more
    | .span .. :: _ => .seq #[hl] :: output
    | .tactics .. :: _ => .seq #[hl] :: output

def Output.addToken (output : List Output) (token : Token) : List Output :=
  Output.add output (.token token)

/--
Adds a comment token from the whitespace range. Unlike `addToken`, this keeps the token _outside_ an
open tactic region (like `addText` does for whitespace), so a comment in a token's leading whitespace
stays adjacent to its surrounding whitespace rather than being pulled into the tactic content. This
matters for indented directive comments (`-- ANCHOR:`/`--^ PROOF_STATE:`), whose indentation must
stay on the same line as the comment for the extractor.
-/
def Output.addWhitespaceToken (output : List Output) (token : Token) : List Output :=
  match output with
  | [] => [.seq #[.token token]]
  | .seq left :: more =>
    if left.all (·.isEmpty) then
      Output.addWhitespaceToken more token
    else
      .seq (left.push (.token token)) :: more
  | .span .. :: _ => .seq #[.token token] :: output
  | t@(.tactics ..) :: more => t :: Output.addWhitespaceToken more token

def Output.addUnparsed (output : List Output) (text : String) : List Output :=
  Output.add output (.unparsed text)

open Highlighted in
def Output.openSpan
    (output : List Output)
    (messages : Array Highlighted.Message)
    (startPos : Compat.String.Pos) (endPos : Option Compat.String.Pos) :
    List Output :=
  match output with
  | t@(.tactics _ start stop) :: output' =>
    if start == startPos && (endPos.map (fun e => (stop ≤ e : Bool)) |>.getD false) then
      t :: Output.openSpan output' messages startPos endPos
    else
      .span messages startPos endPos :: output
  | h@(.seq hl) :: output' =>
    if hl.all (·.isEmpty) then
      h :: Output.openSpan output' messages startPos endPos
    else
      .span messages startPos endPos :: output
  | _ => .span messages startPos endPos :: output

def Output.inTacticState (output : List Output) (info : Array (Highlighted.Goal Highlighted)) : Bool :=
  output.any fun
    | .tactics info' _ _ => info == info'
    | _ => false

/--
Whether a currently-open (enclosing) tactic region ends at `endPos` and already shows `info`.
-/
def Output.tailDuplicatesOpen
    (output : List Output) (info : Array (Highlighted.Goal Highlighted)) (endPos : Compat.String.Pos) : Bool :=
  output.any fun
    | .tactics info' _ endPos' => endPos == endPos' && info == info'
    | _ => false

/--
Whether the closest enclosing tactic region shows goals with the same conclusions as `info`. Used to
drop a nested `by` token's initial state when it merely repeats the conclusion already shown by the
tactic that immediately encloses it. This happens for macro tactics such as `have h := by …`, whose
embedded `by` is recorded with the enclosing goal rather than the subproof's.
-/
def Output.conclusionDuplicatesEnclosing
    (output : List Output) (info : Array (Highlighted.Goal Highlighted)) : Bool :=
  match output.find? (· matches .tactics ..) with
  | some (.tactics info' _ _) => info'.map (·.conclusion) == info.map (·.conclusion)
  | _ => false

def Output.closeSpan (output : List Output) : List Output :=
  let rec go (acc : Highlighted) : List Output → List Output
    | [] => [.seq #[acc]]
    | .span info _ _ :: more =>
      Output.add more (.span (info.map (fun x => ⟨x.1, x.2⟩)) acc)
    | .tactics info startPos endPos :: more =>
      Output.add more (.tactics info startPos.byteIdx endPos.byteIdx acc)
    | .seq left :: more =>
      go (.seq (left.push acc)) more
  go .empty output

/-- Whether `frame` is an open message span or tactic region. -/
def Output.isOpenRegion (frame : Output) : Bool :=
  match frame with
  | .span .. | .tactics .. => true
  | .seq _ => false

/-- Whether `frame` is an open region that ends at or before `pos`. -/
def Output.endedAt (pos : Compat.String.Pos) (frame : Output) : Bool :=
  match frame with
  | .span _ _ endPos => endPos.all (· ≤ pos)
  | .tactics _ _ endPos => endPos ≤ pos
  | .seq _ => false

def Highlighted.fromOutput (output : List Output) : Highlighted :=
  let rec go (acc : Highlighted) : List Output → Highlighted
    | [] => acc
    | .seq left :: more => go (.seq (left.push acc)) more
    | .span info _ _ :: more => go (.span (info.map (fun x => ⟨x.1, x.2⟩)) acc) more
    | .tactics info startPos endPos :: more => go (.tactics info startPos.byteIdx endPos.byteIdx acc) more
  go .empty output

/-- A message together with the alias table of the command that produced it. -/
structure AliasedMessage where
  message : Message
  aliases : AliasTable

instance : Inhabited AliasedMessage := ⟨⟨default, {}⟩⟩

/-- Messages that share a source range. -/
structure MessageBundle where
  messages : Array AliasedMessage
  non_empty : messages.size > 0

def MessageBundle.first (msgs : MessageBundle) : Message := (msgs.messages[0]'msgs.non_empty).message

def MessageBundle.pos (msgs : MessageBundle) : Lean.Position := msgs.first.pos

def MessageBundle.endPos (msgs : MessageBundle) : Option Lean.Position := msgs.first.endPos

private def _root_.Lean.Position.before (pos1 pos2 : Lean.Position) : Bool :=
  pos1.line < pos2.line || (pos1.line == pos2.line && pos1.column < pos2.column)

private def _root_.Lean.Position.notAfter (pos1 pos2 : Lean.Position) : Bool :=
  pos1.line < pos2.line || (pos1.line == pos2.line && pos1.column ≤ pos2.column)

def bundleMessages (msgs : Array AliasedMessage) : Array MessageBundle := Id.run do
  let mut out := #[]
  let mut curr : Option MessageBundle := none
  for m in msgs.qsort (cmp ·.message ·.message) do
    match curr with
    | none => curr := some ⟨#[m], Nat.zero_lt_succ 0⟩
    | some b =>
      let first := b.first
      if first.pos == m.message.pos && first.endPos == m.message.endPos then
        curr := some {b with
          messages := b.messages.push m,
          non_empty := by rw [Array.size_push]; exact lt_succ_of_lt b.non_empty
        }
      else
        out := out.push b
        curr := some ⟨#[m], Nat.zero_lt_succ 0⟩
  if let some b := curr then out := out.push b
  out
where


  lt_succ_of_lt {n k : Nat} : n < k → n < k + 1 := by
    intro lt
    induction lt <;> apply Compat.Nat.lt_step
    . exact Nat.le.refl
    . assumption

  cmp (m1 m2 : Message) :=
    if m1.pos.before m2.pos then true
    else if m1.pos == m2.pos then
      match m1.endPos, m2.endPos with
      | none, none => true
      | some _, none => false
      | none, some _ => true
      | some e1, some e2 => e2.before e1
    else false

/--
Returns the input's trailing tail position, unless that position is "obviously"
incorrect (i.e., it falls before the end position), in which case the end
position is returned instead.
-/
private def getInfoTrailingOrTailPos? (info : SourceInfo) : Option Compat.String.Pos :=
  /- The following accounts for the fact that some syntax (e.g., the `y` given
     by `stx.identComponents` in the field-syntax case in `highlight'`) carries
     an erroneous `0` trailing tail position -/
  if let .original _ _ _ endPos := info then
    Compat.getInfoTrailingTailPos? info
      |>.map fun trailingPos => if trailingPos < endPos then endPos else trailingPos
  else
    Compat.getInfoTrailingTailPos? info

@[inherit_doc getInfoTrailingOrTailPos?]
def Internal.getTrailingOrTailPos? (stx : Syntax) : Option Compat.String.Pos :=
  getInfoTrailingOrTailPos? stx.getTailInfo

structure HighlightState where
  /-- Messages not yet displayed -/
  messages : Array MessageBundle
  nextMessage : Option (Fin messages.size)
  /-- Output so far. Its open `span` and `tactics` frames carry their own end positions. -/
  output : List Output
  /-- Last source position added to the output -/
  lastPos? : Option Compat.String.Pos := none
  /-- Memoized results of searching for tactic info (by canonical range) -/
  hasTacticCache : Compat.HashMap Compat.Syntax.Range (Array (Syntax × Bool)) := {}
  /-- Memoized results of searching for tactic info in children (by canonical range) -/
  childHasTacticCache : Compat.HashMap Compat.Syntax.Range (Array (Syntax × Bool)) := {}
  /-- Cached already-rendered terms from hovers and proof states. -/
  terms : TermCache Highlighted := {}
  /-- Cached already-rendered terms from hovers and proof states, in an intermediate state -/
  ppTerms : TermCache CodeWithInfos := {}
  /-- Cached rendered terms -/
  fmtTerms : TermCache (Highlighted × String) := {}
  goals : GoalCache := {}
  hyps : RenderCache HypKey (Highlighted.Hypothesis Highlighted) := {}


instance : Inhabited HighlightState := ⟨default, default, default, default, {}, {}, {}, {}, {}, {}, {}⟩

def HighlightState.empty : HighlightState where
  messages := #[]
  nextMessage := none
  output := []

def HighlightState.resetCache (st : HighlightState) : HighlightState :=
  { st with terms := {}, ppTerms := {}, fmtTerms := {}, goals := {}, hyps := {} }

def HighlightState.ofMessages [Monad m] [MonadFileMap m]
    (stx : Syntax) (messages : Array AliasedMessage)
    (startPos? := stx.getPos?) (endPos? := Internal.getTrailingOrTailPos? stx) :
    m HighlightState := do
  let msgs ← bundleMessages <$> messages.filterM (isRelevant ·.message)
  pure {
    messages := msgs
    nextMessage := if h : 0 < msgs.size then some ⟨0, h⟩ else none,
    output := [],
    lastPos? := startPos?
  }
where
  isRelevant (msg : Message) : m Bool := do
    let text ← getFileMap
    let (some s, some e) := (startPos?.map text.toPosition, endPos?.map text.toPosition)
      | return false
    if let some e' := msg.endPos then
      pure <| !(e'.before s) && !(e.before msg.pos)
    else
      pure <| !(msg.pos.before s) && !(e.before msg.pos)

abbrev HighlightM (α : Type) : Type := ReaderT Context (ReaderT InfoTable (StateRefT HighlightState TermElabM)) α

abbrev AliasedHighlightM := ReaderT AliasTable HighlightM

private def modify? (f : α → Option α) : (xs : List α) → Option (List α)
  | [] => none
  | x :: xs =>
    if let some x' := f x then
      some (x' :: xs)
    else (x :: ·) <$> modify? f xs

def HighlightState.openTactic (st : HighlightState) (info : Array (Highlighted.Goal Highlighted)) (startPos endPos : Compat.String.Pos) : HighlightState :=
  if let some out' := modify? update? st.output then
    {st with output := out'}
  else
    { st with output := .tactics info startPos endPos :: st.output }
where
  update?
    | .tactics info' startPos' endPos' =>
      if startPos == startPos' && endPos == endPos' then
        some <| .tactics (info ++ info') startPos' endPos'
      else none
    | _ => none

def HighlightM.openTactic (info : Array (Highlighted.Goal Highlighted)) (startPos endPos : Compat.String.Pos) : HighlightM Unit :=
  modify fun st => st.openTactic info startPos endPos

instance : Inhabited (HighlightM α) where
  default := fun _ _ _ => default

def nextMessage? : HighlightM (Option MessageBundle) := do
  let st ← get
  match st.nextMessage with
  | none => pure none
  | some i => pure (some st.messages[i])

def advanceMessages : HighlightM Unit := do
  modify fun st =>
    if let some ⟨i, _⟩ := st.nextMessage then
      if h : i + 1 < st.messages.size
        then {st with nextMessage := some ⟨i + 1, h⟩}
        else {st with nextMessage := none}
    else st

def needsOpening (pos : Lean.Position) (message : MessageBundle) : Bool :=
  message.pos.notAfter pos

private def leanPosToUtf8Pos (text : FileMap) : Position → Compat.String.Pos :=
  text.lspPosToUtf8Pos ∘ text.leanPosToLspPos

/-- A token kind paired with optional pretty-printer output. -/
abbrev KindWithPPSig := Token.Kind × Option (FormatWithInfos × ContextInfo)

/--
A token kind that might be chosen together with a procedure for rendering it.

Because tokens contain rendered output, and a given syntactic token may have multiple potential
renderings which are chosen based on priority, it's wasteful to compute all the details ahead of
time.
-/
structure KindCandidate (m : Type → Type) where
  shape : Token.Kind
  render : m (Option KindWithPPSig)

/--
A token kind candidate whose rendered information is already ready and doesn't need further
computation.
-/
def KindCandidate.ready [Monad m] (kind : Token.Kind) : KindCandidate m :=
  ⟨kind, pure (some (kind, none))⟩

def tokenNameContext [Monad m] [MonadReaderOf Context m] [MonadLiftT IO m]
    (ci : ContextInfo) (lctx : LocalContext) (ppCtxHash : UInt64) : m NameContext := do
  let cache : IO.Ref _ := (← read).sigCache
  let key := (ppCtxHash, lctx.foldl (fun xs d => (d.fvarId, d.userName, ⟨d.type⟩) :: xs) [])
  let names ←
    match Compat.HashMap.get? (← (cache.get : IO _)).nameContexts key with
    | some (names, deps) =>
      if deps.validIn ci.mctx then return names
      pure (names.instantiateTypes ci.mctx)
    | none =>
      let sanitized := lctx.sanitizeNames.run' { options := ci.options }
      pure (.ofLocalContext sanitized ci.mctx)
  let deps := MVarDeps.ofLocalContext names.lctx ci.mctx
  (cache.modify (fun c => { c with nameContexts := c.nameContexts.insert key (names, deps) }) : IO _)
  return names

open TermDeps in
/-- Determines a kind candidate for a token whose meaning is `expr` according to the info tree. -/
def exprKindCandidate [Monad m] [MonadReaderOf AliasTable m] [MonadReaderOf Context m] [MonadEnv m] [MonadLiftT IO m] [MonadExcept ε m] [MonadMCtx m]
    (ci : ContextInfo) (lctx : LocalContext) (getNames : UInt64 → m NameContext) (stx? : Option Syntax) (expr : Expr)
    (allowUnknownTyped : Bool := false) :
    m (Option (KindCandidate m)) := do
  let ci := delabContext ci
  let cache : IO.Ref _ := (← readThe Context).sigCache
  let runMeta {α} (act : MetaM α) (env := ci.env) (lctx := lctx) : m α := do
    count .runMetaMCalls
    {ci with env := env}.runMetaM lctx act
  let doCollect := (← readThe Context).collectFormat
  -- Print the signature in an empty local context to avoid local auxiliary definitions from
  -- elaboration, which may otherwise shadow in recursive occurrences, leading to spurious `_root_.`
  -- qualifiers. Returns a signature string together with a pretty printed signature for later
  -- resolution by identKind (with both the formatted document and the ContextInfo within which it's
  -- resolved by identKind)
  let ppSig (x : Name) :  m (String × Option (FormatWithInfos × ContextInfo)) :=
    withCategory .signatures do
    let env := constEnv ci.env (← getEnv) x
    let key : SigKey := ⟨x, ppContextHash ci⟩
    let (sigStr, sig, ci) ←
      if let some sigDoc := Compat.HashMap.get? (← (cache.get : IO _)).signatures key then
        pure sigDoc
      else
        let (sig, ci) ← do
          count .delaboratorCalls
          let (sig, ngen) ← runMeta (env := env) (lctx := {}) <|
            withOptions (·.set `pp.tagAppFns true) do
              let sig ← PrettyPrinter.ppSignature x
              pure (sig, ← getNGen)
          pure (sig, { ci with env := env, ngen := ngen })

        let sigStr := toString (← stripNamespaces sig)
        (cache.modify (fun c => { c with signatures := c.signatures.insert key (sigStr, sig, ci) }) : IO _)
        pure (sigStr, sig, ci)
    if doCollect then return (sigStr, some (sig, ci)) else return (sigStr, none)

  -- Pretty-print `ty` in this occurrence's context.
  let ppType (ty : Expr) : m (String × Option (FormatWithInfos × ContextInfo)) := do
    count .delaboratorCalls
    try
      if doCollect then
        let (fi, ngen) ← runMeta <| withOptions (·.set `pp.tagAppFns true) do
          let fi ← PrettyPrinter.ppExprWithInfos ty
          pure (fi, ← getNGen)
        pure (toString fi.fmt, some (fi, { ci with ngen := ngen }))
      else
        let fmt ← runMeta <| Meta.ppExpr ty
        pure (toString fmt, none)
    catch _ => pure ("", none)

  -- The fully instantiated inferred type of `expr`, or `none` if inference fails.  If `expr` is a
  -- free variable, its type can be read directly from the local context.
  let typeOf : m (Option Expr) := do
    if let .fvar x := expr.consumeMData then
      return lctx.find? x |>.map fun decl =>
        if decl.type.hasMVar then (instantiateMVarsCore ci.mctx decl.type).1 else decl.type
    try
      runMeta do pure (some (← instantiateMVars (← Meta.inferType expr)))
    catch _ => pure none

  -- Pretty-print the inferred type of `expr` (a variable, or any expression whose kind is otherwise
  -- unknown).
  let ppTermType : m (String × Option (FormatWithInfos × ContextInfo)) :=
    withCategory .withType do
    match ← typeOf with
    | some ty => ppType ty
    | none => pure ("", none)

  let ppVarType : m (String × Option (FormatWithInfos × ContextInfo)) :=
    withCategory .variableTypes do
    match ← typeOf with
    | none => pure ("", none)
    | some ty =>
      if doCollect || ty.hasMVar || ty.hasLevelMVar then
        ppType ty
      else
        let ppCtxHash := ppContextHash ci
        let key : TermKey := { expr := ty, ppCtxHash := ppCtxHash }
        let names ← getNames ppCtxHash
        match (← (cache.get : IO _)).varTypes.get? key names with
        | some tyStr =>
          count .varTypeCacheHits
          pure (tyStr, none)
        | none =>
          count .varTypeCacheMisses
          let (tyStr, prettySig) ← ppType ty
          let some deps := ofExpr ty names
            | pure (tyStr, prettySig)
          if (← (cache.get : IO _)).varTypes.candidateCount key ≥ maxCandidatesPerKey then
            count .varTypeCacheEvictions
          (cache.modify (fun c => { c with varTypes := c.varTypes.insert key deps tyStr }) : IO _)
          pure (tyStr, prettySig)

  let rec findKind (e : Expr) : m (Option (KindCandidate m)) := do
    match e with
    | Expr.fvar id =>
      let aliases ← readThe AliasTable
      if let some y := aliases.get? (← Compat.mkRefIdentFVar id) then
        return some <| Compat.refIdentCase y
          (onFVar := fun x =>
            let shown := (aliases.sharedId? y).getD (aliases.scoped x)
            if (lctx.find? x).any (·.isAuxDecl) then
              ⟨.const x.name "" none false none, do
                let (tyStr, _) ← ppVarType
                count .delaboratorCalls
                let e ← runMeta <| Meta.ppExpr expr
                -- FIXME the mkSimple is a bit of a kludge
                return some (.const (.mkSimple (toString e)) tyStr none false none, none)⟩
            else
              ⟨.var shown "" none, do
                let (tyStr, prettySig) ← ppVarType
                return some (.var shown tyStr none, prettySig)⟩)
          (onConst := fun x =>
            ⟨.const x "" none false none, do
              -- A message from a declaration that failed to elaborate can refer to its constant,
              -- which then has no signature to show.
              unless (constEnv ci.env (← getEnv) x).contains x do
                return some (.const x "" none false none, none)
              let (sig, prettySig) ← ppSig x
              let docs ← findDocString? (constEnv ci.env (← getEnv) x) x
              return some (.const x sig docs false none, prettySig)⟩)
      else
        let shown := aliases.scoped id
        return some ⟨.var shown "" none, do
          let (tyStr, prettySig) ← ppVarType
          return some (.var shown tyStr none, prettySig)⟩
    | Expr.const name _ =>
      return some ⟨.const name "" none false none, do
        let docs ← findDocString? (constEnv ci.env (← getEnv) name) name
        let (sig, prettySig) ← ppSig name
        return some (.const name sig docs false none, prettySig)⟩
    | Expr.sort _ =>
      if let some stx := stx? then
        let k := stx.getKind
        let docs? ← findDocString? (← getEnv) k
        return some (.ready (.sort docs?))
      else return some (.ready (.sort none))
    | Expr.lit (.strVal s) => return some (.ready (.str (some s) false))
    | Expr.mdata _ e =>
      findKind e
    | _other =>
      if allowUnknownTyped then
        return some ⟨.withType "", do
          let (tyStr, prettySig) ← ppTermType
          if tyStr.isEmpty then return none else return some (.withType tyStr, prettySig)⟩
      else
        return none

  findKind (← instantiateMVars expr)

/--
Finds the appropriate token kind for a token whose meaning is the expression `expr`. When
`collectFormat` is true, also returns the `FormatWithInfos` to be saved as a reflowable type or
signature.
-/
def exprKind [Monad m] [MonadReaderOf AliasTable m] [MonadReaderOf Context m] [MonadEnv m] [MonadLiftT IO m] [MonadExcept ε m] [MonadMCtx m]
    (ci : ContextInfo) (lctx : LocalContext) (getNames : UInt64 → m NameContext) (stx? : Option Syntax) (expr : Expr)
    (allowUnknownTyped : Bool := false) :
    m (Option KindWithPPSig) := do
  let some candidate ← exprKindCandidate ci lctx getNames stx? expr (allowUnknownTyped := allowUnknownTyped)
    | return none
  candidate.render

def termInfoKindCandidate
    [Monad m] [MonadReaderOf AliasTable m] [MonadReaderOf Context m]
    [MonadFileMap m] [MonadEnv m] [MonadFinally m] [MonadLiftT IO m] [MonadExcept ε m] [MonadMCtx m]
    (ci : ContextInfo) (termInfo : TermInfo) (allowUnknownTyped : Bool := false) :
    m (Option (KindCandidate m)) := do
  let some candidate ←
      exprKindCandidate ci termInfo.lctx (tokenNameContext ci termInfo.lctx) termInfo.stx termInfo.expr
        (allowUnknownTyped := allowUnknownTyped)
    | return none
  if !(← readThe Context).definitionsPossible then return some candidate
  return some { candidate with
    render := do
      let k ← candidate.render
      if let some (.const name sig docs _isDef pp?, prettySig) := k then
        let isDef ← withEnv (constEnv ci.env (← getEnv) name) <| isDefinition name termInfo.stx
        return some (.const name sig docs isDef pp?, prettySig)
      return k }

def termInfoKind
    [Monad m] [MonadReaderOf AliasTable m] [MonadReaderOf Context m]
    [MonadFileMap m] [MonadEnv m] [MonadFinally m] [MonadLiftT IO m] [MonadExcept ε m] [MonadMCtx m]
    (ci : ContextInfo) (termInfo : TermInfo) (allowUnknownTyped : Bool := false) :
    m (Option KindWithPPSig) := do
  let some candidate ← termInfoKindCandidate ci termInfo (allowUnknownTyped := allowUnknownTyped)
    | return none
  candidate.render

def infoKindCandidate [Monad m] [MonadReaderOf AliasTable m] [MonadReaderOf Context m]
    [MonadFileMap m] [MonadEnv m] [MonadFinally m] [MonadLiftT IO m] [MonadExcept ε m] [MonadMCtx m]
    (ci : ContextInfo) (info : Info) (allowUnknownTyped : Bool := false) :
    m (Option (KindCandidate m)) := do
  match info with
    | .ofTermInfo termInfo => termInfoKindCandidate ci termInfo (allowUnknownTyped := allowUnknownTyped)
    | .ofFieldInfo fieldInfo =>
      return some ⟨.const fieldInfo.projName "" none false none, do
        count .runMetaMCalls
        count .delaboratorCalls
        return some (← fieldInfoKind ci fieldInfo, none)⟩
    | .ofOptionInfo oi =>
      let doc := (← getOptionDecls).find? oi.optionName |>.map (·.descr)
      pure <| some (.ready (.option oi.optionName oi.declName doc))
    | .ofCompletionInfo _ => pure none
    | .ofTacticInfo _ => pure none
    | .ofCommandInfo _ => pure none
    | .ofMacroExpansionInfo _ => pure none
    | .ofUserWidgetInfo _ => pure none
    | _ =>
      pure none

def infoKind [Monad m] [MonadReaderOf AliasTable m] [MonadReaderOf Context m]
    [MonadFileMap m] [MonadEnv m] [MonadFinally m] [MonadLiftT IO m] [MonadExcept ε m] [MonadMCtx m]
    (ci : ContextInfo) (info : Info) (allowUnknownTyped : Bool := false) :
    m (Option KindWithPPSig) := do
  let some candidate ← infoKindCandidate ci info (allowUnknownTyped := allowUnknownTyped)
    | return none
  candidate.render

/--
All info nodes whose canonical span matches `stx`, via the pre-built range index when `stx` has a
canonical range, in the same order that filtering traversals of `trees` would produce.
-/
def infoNodesFor (trees : Array AliasedInfoTree) (stx : Syntax) :
    HighlightM (Array InfoNode) := do
  match stx.getRange? (canonicalOnly := true) with
  | some rng => return (← readThe InfoTable).nodesFor rng
  | none => return trees.flatMap fun t =>
    (infoForSyntax t.tree stx).toArray.map fun (ci, info) => { ci, info, aliasedEnv := t.aliasedEnv }

/-- Runs `act` with the final environment and the alias table of a command. -/
def withAliasedEnv (aliasedEnv : AliasedEnv) (act : AliasedHighlightM α) : HighlightM α :=
  withEnv aliasedEnv.env (act.run aliasedEnv.aliases)

/--
Runs `act` in the final environment of the command that produced the first info node for `stx`.
-/
def withCommandEnv (trees : Array AliasedInfoTree) (stx : Syntax) (act : HighlightM α) : HighlightM α := do
  if let some node := (← infoNodesFor trees stx)[0]? then
    withEnv node.aliasedEnv.env act
  else
    act

def kindCandidatesByPriority
    (trees : Array AliasedInfoTree) (stx : Syntax) (allowUnknownTyped : Bool := false) :
    HighlightM (Array (InfoNode × KindCandidate AliasedHighlightM)) := do
  let mut candidates := #[]
  for node in (← infoNodesFor trees stx) do
    if let some candidate ← withAliasedEnv node.aliasedEnv
        (infoKindCandidate node.ci node.info (allowUnknownTyped := allowUnknownTyped)) then
      candidates := candidates.push (node, candidate)
  return candidates.insertionSort (·.2.shape.priority > ·.2.shape.priority)

def anonCtorKind
    (trees : Array AliasedInfoTree) (stx : Syntax) :
    HighlightM (Option Token.Kind) := do
  for (node, candidate) in ← kindCandidatesByPriority trees stx do
    match candidate.shape with
    | .const .. | .anonCtor .. =>
      let some (kind, _) ← withAliasedEnv node.aliasedEnv candidate.render
        | continue
      return match kind with
      | .const n sig doc? _ ppSig? => some <| .anonCtor n sig doc? ppSig?
      | .anonCtor .. => some kind
      | _ => none
    | _ => return none
  return none

partial def renderTagged [Monad m] [MonadReaderOf AliasTable m] [MonadReaderOf Context m]
    [MonadFileMap m] [MonadEnv m] [MonadFinally m] [MonadLiftT IO m] [MonadExcept ε m] [MonadMCtx m]
    (outer : Option Token.Kind) (doc : CodeWithInfos)
    (tagEnv : ContextInfo → Environment → Environment := fun _ env => env) :
    m Highlighted := do
  match doc with
  | .text txt => do
    -- TODO: fix this upstream in Lean so the infoview also benefits - this hack is terrible
    let mut todo := txt
    let mut toks : Highlighted := .empty
    while !todo.isEmpty do
      let ws := Compat.String.takeWhile todo (·.isWhitespace)
      unless ws.isEmpty do
        toks := toks ++ .text ws
        todo := Compat.String.drop todo ws.length

      let mut foundKw := false
      for kw in ["let", "fun", "do", "match", "with", "if", "then", "else", "break", "continue", "for", "in", "mut"] do
        if kw.isPrefixOf todo && tokenEnder (Compat.String.drop todo kw.length) then
          foundKw := true
          toks := toks ++ .token ⟨.keyword none none none, kw⟩
          todo := Compat.String.drop todo kw.length
          break
      if foundKw then continue -- for whitespace or subsequent keywords

      -- It's not enough to just push a text node when the token kind isn't set, because that breaks
      -- the code that matches Highlighted against strings for extraction. Instead, we need to split
      -- into tokens vs whitespace here. This assumes there's no comments, because it's used for
      -- pretty printer output.
      let tok := Compat.String.takeWhile todo (!·.isWhitespace)
      unless tok.isEmpty do
        toks := toks ++ .token ⟨outer.getD .unknown, tok⟩
        todo := Compat.String.drop todo tok.length

    pure toks
  | .tag t doc' =>
    let {ctx, info, children := _} := t.info.val
    withEnv (tagEnv ctx (← getEnv)) do
    if let .text tok := doc' then
      let wsPre := Compat.String.takeWhile tok (·.isWhitespace)
      let wsPost := Compat.String.takeRightWhile tok (·.isWhitespace)
      let k := ((← infoKind ctx info).map (·.1)).getD .unknown
      pure <| .seq #[.text wsPre, .token ⟨k, Compat.String.trim tok⟩, .text wsPost]
    else
      let k? := (← infoKind ctx info).map (·.1)
      renderTagged k? doc' tagEnv
  | .append xs => xs.mapM (renderTagged outer · tagEnv) <&> (·.foldl (init := .empty) (· ++ ·))
where
  tokenEnder str := str.isEmpty || !(Compat.String.Pos.get str 0 |>.isAlphanum)

partial def codeWithInfosIsString? (code : CodeWithInfos) : Option String := do
  match code with
  | .text s => pure s
  | .append xs =>
    let xs ← xs.mapM codeWithInfosIsString?
    pure <| xs.foldl (init := "") (· ++ ·)
  | .tag .. => failure

section Compat
partial def messageContents
    (message : Message) (highlightTerms : Bool := true) :
    AliasedHighlightM (Highlighted.MessageContents Highlighted) := do
  withCategory .messages <| withOptions (pp.sanitizeNames.set · true) do
    let head := if message.caption != "" then message.caption ++ ":\n" else ""
    let body ←
      withOptions (·.set `pp.tagAppFns true) do
        Lean.Widget.msgToInteractive message.data true
    return .append #[.text head, ← convert body]
where
  convert (txt : TaggedText MsgEmbed) : AliasedHighlightM (Highlighted.MessageContents Highlighted) :=
    match txt with
    | .text str => pure (.text str)
    | .append xs => .append <$> xs.mapM convert
    | .tag embed _ =>
      let render (e : CodeWithInfos) : AliasedHighlightM Highlighted :=
        if highlightTerms then
          try renderTagged none e (tagEnv := fun ctx _ => ctx.env)
          catch | _ => pure <| .text e.pretty
        else
          pure <| .text e.pretty
      Compat.msgEmbedCase (α := AliasedHighlightM (Highlighted.MessageContents Highlighted)) embed
        (onExpr := fun e =>
          if let some txt := codeWithInfosIsString? e then pure <| .text txt
          else .term <$> render e)
        (onGoal := fun g => do
          let mut hypotheses : Array (Highlighted.Hypothesis Highlighted) := #[]
          for h in g.hyps do
            -- TODO mvar ctx?
            let mut names : Array Token := #[]
            let t ← render h.type
            let v? ← h.val?.mapM render
            let v := v?.map (.text " := " ++ ·.indent 2) |>.getD .empty
            for x in h.names, fv in h.fvarIds do
              let nk := .var (← (← readThe AliasTable).varId fv) t.toString none
              names := names.push ⟨nk, Compat.nameString x⟩
            hypotheses := hypotheses.push ⟨names, t ++ v, none⟩
          let conclusion ← render g.type
          let g := {
            name := g.userName?.map Compat.nameString
            goalPrefix := g.goalPrefix,
            hypotheses,
            conclusion
          }
          return .goal g)
        (onTrace := fun _indent cls msg collapsed children => do
          let msg ← convert msg
          let children ← match children with
            | .strict xs => xs.mapM convert
            | .lazy xs => xs.val.children.mapM fun x => do
              let child ← Lean.Widget.msgToInteractive x.val true
              convert child
          return .trace cls msg children collapsed)
        (onWidget := fun _wi alt => convert alt)
end Compat

partial def openWhile (shouldOpen : MessageBundle → Bool) : HighlightM Unit := do
  let text ← getFileMap
  if let some msg ← nextMessage? then
    if shouldOpen msg then
      advanceMessages
      let txt ← msg.messages.mapM fun { message := m, aliases } => do
          let kind : Highlighted.Span.Kind :=
            match SubVerso.Highlighting.Messages.severity m with
            | .error => .error
            | .warning => .warning
            | .information => .info
          let str ← withReader (·.noDefinitions) ((messageContents m).run aliases)
          pure ⟨kind, str⟩

      modify fun st =>
        {st with
          output := Output.openSpan st.output txt (leanPosToUtf8Pos text msg.pos) (msg.endPos.map (leanPosToUtf8Pos text))
        }
      openWhile shouldOpen

/-- Opens the message spans that begin at or before `pos`. -/
def openUntil (pos : Lean.Position) : HighlightM Unit :=
  openWhile (needsOpening pos)

/--
Opens the message spans for a content item that spans `pos` (inclusive) to `stop` (exclusive): a
message that begins inside the item annotates the whole item.
-/
def openFor (pos stop : Lean.Position) : HighlightM Unit :=
  openWhile (fun msg => needsOpening pos msg || msg.pos.before stop)

/--
Renders the pending messages that begin before `pos` as  points at the current output position.

This should be used only in unparsed regions.
-/
partial def emitPointsBefore (pos : Lean.Position) : HighlightM Unit := do
  if let some msg ← nextMessage? then
    if msg.pos.before pos then
      advanceMessages
      for { message := m, aliases } in msg.messages do
        let kind := Highlighted.Span.Kind.ofSeverity (SubVerso.Highlighting.Messages.severity m)
        let str ← withReader (·.noDefinitions) ((messageContents m).run aliases)
        modify fun st => { st with output := Output.add st.output (.point kind str) }
      emitPointsBefore pos

/-- Closes the message spans and tactic regions that end at or before `pos`, innermost first. -/
partial def closeUntil (pos : Compat.String.Pos) : HighlightM Unit := do
  let more ← modifyGet fun st =>
    match st.output.find? Output.isOpenRegion with
    | some frame =>
      if Output.endedAt pos frame then (true, {st with output := Output.closeSpan st.output})
      else (false, st)
    | none => (false, st)

  if more then closeUntil pos

/-- Records the corresponding source position of the syntax most recently added to the output. -/
def setLastPos (lastPos? : Option Compat.String.Pos) : HighlightM Unit := do
  modify fun st => { st with lastPos? }

/--
Returns a set of message start and end positions between `startPos` and `endPos` (inclusive).

This is used for splitting unparsed regions so that messages appear within the proper spans.
-/
def collectMessageBoundariesBetween (startPos endPos : Compat.String.Pos)
    : HighlightM (Compat.HashSet Compat.String.Pos) := do
  let text ← getFileMap
  let { messages, nextMessage, output, .. } ← get
  let mut boundaries : Compat.HashSet Compat.String.Pos := {}
  -- Add in-range end positions of open message spans:
  for frame in output do
    if let .span _ _ (some e) := frame then
      if startPos ≤ e && e < endPos then
        boundaries := boundaries.insert e
  -- Add in-range start and end positions of upcoming messages:
  if let some nextMessage := nextMessage then
    for msg in messages[nextMessage:] do
      let msgPosUtf8 := leanPosToUtf8Pos text msg.pos
      -- TODO: decide how we want to handle messages with no end location or an end
      -- location equal to the starting position (for now, we go to the next whitespace)
      let nextWhitespace :=
        let nextPos := Compat.String.Pos.next text.source msgPosUtf8  -- ensure we don't have a 0-length span
        let remaining := Compat.Substring.mk text.source nextPos (Compat.String.endPos text.source)
        remaining.takeWhile (!·.isWhitespace) |>.stopPos
      if startPos ≤ msgPosUtf8 && msgPosUtf8 ≤ endPos then
        boundaries := boundaries.insert msgPosUtf8
        -- If the message has no end position, run to the next whitespace
        if msg.endPos.isNone && nextWhitespace ≤ endPos then
          boundaries := boundaries.insert nextWhitespace
      if let some msgEndPos := msg.endPos then
        let msgEndPosUtf8 := leanPosToUtf8Pos text msgEndPos
        if startPos ≤ msgEndPosUtf8 && msgEndPosUtf8 ≤ endPos then
          -- If the message ends where it starts, run to the next whitespace
          if msgEndPosUtf8 == msgPosUtf8 then
            boundaries := boundaries.insert nextWhitespace
          else
            boundaries := boundaries.insert msgEndPosUtf8
  return boundaries

/-- The current character of a string iterator, or `none` at the end. -/
private def peekChar (iter : Compat.String.Iterator) : Option Char :=
  if h : iter.hasNext then some (iter.curr' h) else none

/-- Emits an accumulated whitespace run as text. -/
private def emitWhitespaceText (s : String) : HighlightM Unit :=
  unless s.isEmpty do
    modify fun st => { st with output := Output.addText st.output s }

/-- Emits a non-empty comment token, keeping it outside any open tactic region. -/
private def emitWhitespaceToken (k : Token.Kind) (s : String) : HighlightM Unit :=
  unless s.isEmpty do
    modify fun st => { st with
      output := Output.addWhitespaceToken st.output ⟨k, s⟩
    }

/-- Returns the iterator at the newline ending a line comment, or at end of string. -/
private def scanLineCommentEnd (start : Compat.String.Iterator) : Compat.String.Iterator := Id.run do
  let mut iter := start
  while h : iter.hasNext do
    if iter.curr' h == '\n' then break
    iter := iter.next
  return iter

/--
Scans a depth-balanced block comment body from just after the opening `/-`.

Returns the iterator at the `-` of the outermost closing `-/` and the iterator just after that
closing delimiter, or `none` if the comment is unterminated.
-/
private def scanBlockCommentEnd (start : Compat.String.Iterator) :
    Option (Compat.String.Iterator × Compat.String.Iterator) := Id.run do
  let mut iter := start
  let mut depth := 1
  let mut sawSlash := false
  let mut sawDash := false
  while h : iter.hasNext do
    let c := iter.curr' h
    let iter' := iter.next' h
    if c == '/' && sawDash then
      depth := depth - 1
      sawSlash := false
      sawDash := false
      if depth == 0 then
        return some (iter.prev, iter')
    else if c == '-' && sawSlash then
      depth := depth + 1
      sawSlash := false
      sawDash := false
    else
      sawSlash := c == '/'
      sawDash := c == '-'
    iter := iter'
  return none

/-- Emits a trivia text run, optionally requiring it to contain only whitespace. -/
private def emitTriviaRun (strict : Bool)
    (runStart iter : Compat.String.Iterator) : HighlightM Bool := do
  let run := runStart.extract iter
  if strict && !run.all (·.isWhitespace) then
    return false
  emitWhitespaceText run
  return true

/-- Implementation loop for `emitTriviaCore`, scanning once while emitting accepted trivia pieces. -/
private partial def emitTriviaCoreLoop (strict : Bool)
    (runStart iter : Compat.String.Iterator) : HighlightM Bool := do
  if h : iter.hasNext then
    let c := iter.curr' h
    let next := iter.next' h
    if c == '-' && peekChar next == some '-' then
      if !(← emitTriviaRun strict runStart iter) then
        return false
      emitWhitespaceToken .commentDelim "--"
      let iter' := scanLineCommentEnd next.next
      emitWhitespaceToken .lineComment (next.next.extract iter')
      emitTriviaCoreLoop strict iter' iter'
    else if c == '/' && peekChar next == some '-' then
      if !(← emitTriviaRun strict runStart iter) then
        return false
      if let some (bodyEnd, iter') := scanBlockCommentEnd next.next then
        emitWhitespaceToken .commentDelim "/-"
        emitWhitespaceToken .blockComment (next.next.extract bodyEnd)
        emitWhitespaceToken .commentDelim "-/"
        emitTriviaCoreLoop strict iter' iter'
      else if strict then
        return false
      else
        -- Unterminated block comment: leave the `/-` in the (text) run.
        emitTriviaCoreLoop strict iter next
    else if strict && !c.isWhitespace then
      return false
    else
      emitTriviaCoreLoop strict runStart next
  else
    emitTriviaRun strict runStart iter

/--
Splits a whitespace-and-comment trivia string into whitespace runs and comment tokens, emitting
each to the output in source order. Comment delimiters (`--`, `/-`, `-/`) are emitted as
`.commentDelim` tokens, distinct from the `.lineComment`/`.blockComment` body text. Doc comments are
real syntax nodes and thus handled elsewhere.

`strict := false` is for genuine token trivia (leading/trailing whitespace+comments), where malformed
comment-looking text should remain text. `strict := true` is for source gaps: the scan succeeds only
if the whole segment is whitespace plus well-formed comments.
-/
private def emitTriviaCore (s : String) (strict : Bool) : HighlightM Bool := do
  -- Fast path: a comment can only contain `-` or `/`, so a string without either is pure
  -- whitespace and is emitted as a single run (matching the previous behavior exactly).
  if !s.any (fun c => c == '-' || c == '/') then
    if strict && !s.all (·.isWhitespace) then
      return false
    emitWhitespaceText s
    return true
  let iter := s.compatIter
  emitTriviaCoreLoop strict iter iter

/--
Splits a whitespace-and-comment trivia string into whitespace runs and comment tokens, emitting
each to the output in source order. Comment delimiters (`--`, `/-`, `-/`) are emitted as
`.commentDelim` tokens, distinct from the `.lineComment`/`.blockComment` body text. Doc comments are
real syntax nodes and thus handled elsewhere.
-/
def emitTrivia (s : String) : HighlightM Unit := do
  let _ ← emitTriviaCore s (strict := false)

/--
Attempts to emit a source gap as trivia. If the whole gap is not whitespace plus well-formed
comments, restores the highlighting state and returns `false`.
-/
private def tryEmitTriviaOnly (s : String) : HighlightM Bool := do
  let st ← get
  let ok ← emitTriviaCore s (strict := true)
  unless ok do
    set st
  return ok

/-- Adds to the output any source (if any exists) lying between the last added position and `pos`. -/
def fillMissingSourceUpTo (pos : Compat.String.Pos) : HighlightM Unit := do
  if let some lastPos := (← get).lastPos? then
    if lastPos < pos then
      let text ← getFileMap
      let boundaries ← collectMessageBoundariesBetween lastPos pos
      let boundaries := boundaries.insertMany #[lastPos, pos]
      let boundaries := boundaries.toArray.qsort (· < ·)
      for i in [1 : boundaries.size] do
        let startPos := boundaries[i - 1]!
        let endPos := boundaries[i]!
        openUntil <| text.toPosition startPos
        let string := Compat.Substring.mk text.source startPos endPos |>.toString
        unless (← tryEmitTriviaOnly string) do
          -- Gaps are arbitrary un-attributed source, not guaranteed to be whitespace+comments, so
          -- emit them verbatim rather than risk mis-tokenizing non-comment text as comments.
          modify fun st => { st with output := Output.addUnparsed st.output string }
        closeUntil endPos
        setLastPos endPos

def emitString (pos endPos : Compat.String.Pos) (string : String) : HighlightM Unit := do
  if (← read).includeUnparsed then fillMissingSourceUpTo pos
  let text ← getFileMap
  openFor (text.toPosition pos) (text.toPosition endPos)
  modify fun st => {st with output := Output.addText st.output string}
  closeUntil endPos
  setLastPos endPos

def emitString' (string : String) : HighlightM Unit :=
  modify fun st => {st with output := Output.addText st.output string}

def emitToken (blame : Syntax) (info : SourceInfo) (token : Token) : HighlightM Unit := do
  if (← read).includeUnparsed then
    if let some pos := blame.getPos? then
      fillMissingSourceUpTo pos
  let text ← getFileMap

  let .original leading pos trailing endPos := info
    | match info with
      | .synthetic b e =>
        let str := Compat.String.Pos.extract text.source b e
        throwError "Syntax {blame} not original, can't highlight: '{str}'"
      | _ => throwError "Syntax {blame} not original, can't highlight: {repr info}"

  emitTrivia leading.toString
  let stop : Compat.String.Pos := pos + token.content
  openFor (text.toPosition pos) (text.toPosition stop)
  modify fun st => { st with output := Output.addToken st.output token }
  closeUntil endPos
  emitTrivia trailing.toString
  let trailingPos := Internal.getTrailingOrTailPos? blame
  setLastPos trailingPos

def emitToken' (token : Token) : HighlightM Unit := do
  modify fun st => {st with output := Output.addToken st.output token}

def _root_.Lean.Elab.Info.isOriginal (i : Info) : Bool :=
  match i.stx.getHeadInfo, i.stx.getTailInfo with
  | .original .., .original .. => true
  | _, _ => false

partial def subsyntaxes (stx : Syntax) : Array Syntax := Id.run do
  match stx with
  | .node _ _ children =>
    let mut stxs := children
    for s in children.map subsyntaxes do
      stxs := stxs ++ s
    stxs
  | _ => #[]

def hasTactics (stx : Syntax) : HighlightM Bool := do
  let rng? := stx.getRange?
  if let some rng := rng? then
    if let some m := Compat.HashMap.get? (← get).hasTacticCache rng then
      for (stx', res) in m do
        if stx' == stx then return res

  if let some info := (← readThe InfoTable).tacticInfo? stx then
    for (_, ti, _) in info do
      if ti.stx == stx then
        if let some rng := rng? then
          modify fun st =>
            let v := Compat.HashMap.get? st.hasTacticCache rng |>.getD #[] |>.push (stx, true)
            {st with hasTacticCache := st.hasTacticCache.insert rng v}
        return true

  if let some rng := rng? then
    modify fun st =>
      let v := Compat.HashMap.get? st.hasTacticCache rng |>.getD #[] |>.push (stx, false)
      {st with hasTacticCache := st.hasTacticCache.insert rng v}
  return false

partial def childHasTactics (stx : Syntax) : HighlightM Bool := do
  let rng? := stx.getRange?
  if let some rng := rng? then
    if let some m := Compat.HashMap.get? (← get).childHasTacticCache rng then
      for (stx', res) in m do
        if stx' == stx then return res

  let mut res := false
  if let .node _ _ children := stx then
    for s in children do
      if ← hasTactics s then
        res := true
        break
      if ← childHasTactics s then
        res := true
        break

  if let some rng := rng? then
    modify fun st =>
      let v := Compat.HashMap.get? st.childHasTacticCache rng |>.getD #[] |>.push (stx, res)
      {st with childHasTacticCache := st.childHasTacticCache.insert rng v}

  return res

partial def _root_.Lean.Widget.TaggedText.oneLine (txt : TaggedText α) : Bool :=
  match txt with
  | .text txt => !(txt.contains '\n')
  | .tag _ doc => doc.oneLine
  | .append docs => docs.all (·.oneLine)

partial def _root_.Lean.Widget.TaggedText.indent (doc : TaggedText α) : TaggedText α :=
  let rec indent'
    | .text txt => .text (txt.replace "\n" "\n  ")
    | .tag t doc' => .tag t (indent' doc')
    | .append docs => .append (docs.map indent')
  .append #[.text "  ", indent' doc]

open TermDeps in
@[specialize]
def cachedTerm
    (cache : HighlightState → TermCache α) (setCache : HighlightState → TermCache α → HighlightState)
    (key : TermKey) (ctx : NameContext) (render : Expr → AliasedHighlightM α) : AliasedHighlightM α := do
  if key.expr.val.hasMVar then
    count .termCacheUncached
    return ← render key.expr.val
  if let some v := (cache (← get)).get? key ctx then
    count .termCacheHits
    return v
  count .termCacheMisses
  let v ← render key.expr.val
  let some deps := ofExpr key.expr.val ctx
    | return v
  if (cache (← get)).candidateCount key ≥ maxCandidatesPerKey then
    count .termCacheEvictions
  modify fun st => setCache st ((cache st).insert key deps v)
  return v

def renderOrGet (key : TermKey) (ctx : NameContext) (render : Expr → AliasedHighlightM Highlighted) :
    AliasedHighlightM Highlighted :=
  cachedTerm (·.terms) (fun st c => { st with terms := c }) key ctx render

def renderOrGetCodeWithInfos (key : TermKey) (ctx : NameContext) (render : Expr → AliasedHighlightM CodeWithInfos) :
    AliasedHighlightM CodeWithInfos :=
  cachedTerm (·.ppTerms) (fun st c => { st with ppTerms := c }) key ctx render


/--
Trims leading/trailing whitespace from a tagged text node, lifting the
whitespace outside the tag.

This works around Lean's pretty printer tagging the spaces around operators.
-/
private def liftTagWhitespace (n : Nat) (s : String) : Std.Format :=
  let trimmed := Compat.String.trim s
  if trimmed.isEmpty then .text s
  else
    let pre := Compat.String.takeWhile s (·.isWhitespace)
    let post := Compat.String.takeRightWhile s (·.isWhitespace)
    let core := Std.Format.tag n (.text trimmed)
    if pre.isEmpty then
      if post.isEmpty then core
      else core.append (.text post)
    else
      if post.isEmpty then (Std.Format.text pre).append core
      else ((Std.Format.text pre).append core).append (.text post)

/--
Cleans up the tags in a `Std.Format`, at the same time saving the the ones that are relevant for
SubVerso output. The contents of tags are simplified for export, tags that aren't directly on tokens are discarded, and whitespace is normalize.
-/
private partial def cleanFormatTags
    (infos : InfoPerPos) (ci : ContextInfo)
    (f : Std.Format) :
    StateT (Array (Nat × TokenAnnotation)) AliasedHighlightM Std.Format := do
  match f with
  | .tag n (.text s) =>
    if let some info := Compat.InfoPerPos.get? infos n then
      if let some (kind, _) ← infoKind ci info then
        modify (·.push (n, Token.Kind.toAnnotation kind))
    return liftTagWhitespace n s
  | .tag _ sub =>
    cleanFormatTags infos ci sub
  | .append f1 f2 =>
    .append <$> cleanFormatTags infos ci f1 <*> cleanFormatTags infos ci f2
  | .nest n sub =>
    .nest n <$> cleanFormatTags infos ci sub
  | .group sub b =>
    return .group (← cleanFormatTags infos ci sub) b
  | other => return other

@[inherit_doc cleanFormatTags]
def resolveFormatAnnotations
    (fmt : Std.Format) (infos : InfoPerPos) (ci : ContextInfo) :
    AliasedHighlightM (Std.Format × Array (Nat × TokenAnnotation)) :=
  -- Positions in pretty-printer output are indices into the format data structure, not real source
  -- positions. Setting `definitionsPossible` to false prevents `isDefinition` from calling
  -- `getDeclarationRange?` on syntax with these fake positions, which would cause
  -- `codepointPosToUtf16PosFrom` to loop when the FileMap's string is shorter. These synthetic
  -- positions are often very large numbers (91620430928 was observed in practice), and
  -- `codepointPosToUtf16PosFromAux` loops that many times.
  withTheReader Context (·.noDefinitions) <| cleanFormatTags infos ci fmt #[]

/-- Simplifies a complete `FormatWithInfos` into a format data JSON string. -/
private def resolveFormatWithInfos (prettySig : Option (FormatWithInfos × ContextInfo)) : AliasedHighlightM (Option String) := do
  let some (fi, ci) := prettySig | return none
  try
    let (fmt', annots) ← resolveFormatAnnotations fi.fmt fi.infos ci
    return some (formatDataToJson fmt' annots)
  catch _ => return none

def identKind
    (trees : Array AliasedInfoTree) (stx : TSyntax `ident)
    (allowUnknownTyped : Bool := false) :
    HighlightM Token.Kind := do
  for (node, candidate) in ← kindCandidatesByPriority trees stx allowUnknownTyped do
    let some (kind, kindSig) ← withAliasedEnv node.aliasedEnv candidate.render
      | continue
    match kind with
    | .const name sig docs isDef none =>
      return .const name sig docs isDef (← withAliasedEnv node.aliasedEnv (resolveFormatWithInfos kindSig))
    | .var id tyStr none =>
      return .var id tyStr (← withAliasedEnv node.aliasedEnv (resolveFormatWithInfos kindSig))
    | _ => return kind
  return .unknown

/--
The inferred type of a literal (e.g. a numeral), as a pretty-printed string and optional reflowable
format. Unlike `identKind`, this just reads the type of the literal's own elaboration info rather
than classifying it. A numeral should never be treated as, say, the `OfNat.ofNat` constant.
-/
def literalType (trees : Array AliasedInfoTree) (stx : Syntax) :
    HighlightM (Option String × Option String) := do
  for { ci, info, aliasedEnv } in (← infoNodesFor trees stx) do
    -- `exprKind` (with `allowUnknownTyped`) reports a non-`const`/`var`/`sort`/`str` expression —
    -- which a numeral's `OfNat.ofNat …`/literal application is — as `.withType <type>`.
    let some candidate ← withAliasedEnv aliasedEnv (infoKindCandidate ci info (allowUnknownTyped := true))
      | continue
    let .withType .. := candidate.shape | continue
    if let some (.withType ty, prettySig) ← withAliasedEnv aliasedEnv candidate.render then
      return (some ty, ← withAliasedEnv aliasedEnv (resolveFormatWithInfos prettySig))
  return (none, none)

/-- Render a term, caching it. -/
def renderOrGetWithFormat (key : TermKey) (ctx : NameContext)
    (render : Expr → AliasedHighlightM (Highlighted × String)) : AliasedHighlightM (Highlighted × String) :=
  cachedTerm (·.fmtTerms) (fun st c => { st with fmtTerms := c }) key ctx render

def showsMVars (mctx : MetavarContext) (names : NameContext) (conclusion : Expr) : Bool := Id.run do
  if conclusion.hasMVar then return true
  for decl in names.lctx do
    if (names.typeOf? decl.fvarId |>.getD decl.type).hasMVar then return true
    if let .ldecl _ _ _ _ value false _ := decl then
      if (instantiateMVarsCore mctx value).1.hasMVar then return true
  return false

open TermDeps in
/--
Looks up a hypothesis key, returning the cached value if found. If not, it creates and caches the
highlighted hypothesis using `render`.
-/
def cachedHypothesis (key : HypKey) (ctx : NameContext)
    (render : AliasedHighlightM (Highlighted.Hypothesis Highlighted)) :
    AliasedHighlightM (Highlighted.Hypothesis Highlighted) := do
  let roots := key.roots
  if roots.any (·.hasMVar) then
    count .hypCacheUncached
    return ← render
  if let some hyp := (← get).hyps.get? key ctx then
    count .hypCacheHits
    return hyp
  count .hypCacheMisses
  let hyp ← render
  let some deps := ofExprs roots ctx
    | return hyp
  if (← get).hyps.candidateCount key ≥ maxCandidatesPerKey then
    count .hypCacheEvictions
  modify fun st => { st with hyps := st.hyps.insert key deps hyp }
  return hyp

def highlightGoals (ci : ContextInfo) (aliasedEnv : AliasedEnv) (goals : List MVarId) :
    HighlightM (Array (Highlighted.Goal Highlighted)) := withAliasedEnv aliasedEnv <| withTheReader Context (·.noDefinitions) do
  let mut goalView := #[]
  let doCollectFormat := (← readThe Context).collectFormat
  let ppCtxHash := ppContextHash ci
  for g in goals do
    let mut hyps := #[]
    let some mvDecl := ci.mctx.findDecl? g
      | continue
    let goalKey : GoalKey := { goal := g, ppCtxHash }
    if let some goal := (← get).goals.get? goalKey mvDecl ci.mctx then
      count .goalCacheHits
      goalView := goalView.push goal
      continue
    let name := if mvDecl.userName.isAnonymous then none else some mvDecl.userName.eraseMacroScopes.toString
    let lctx := mvDecl.lctx |>.sanitizeNames.run' {options := (← getOptions)}

    -- Tell the delaborator to tag functions that are being applied. Otherwise,
    -- functions have no tooltips or binding info in tactics.
    -- cf https://leanprover.zulipchat.com/#narrow/stream/270676-lean4/topic/Function.20application.20delaboration/near/265800665
    let maxHeartbeats : Nat := (← getNatOption `maxHeartbeats)
    let options := ci.options |>.set `pp.tagAppFns true |>.set `maxHeartbeats maxHeartbeats
    let ci' := delabContext { ci with options }
    let runMeta {α} (act : MetaM α) : AliasedHighlightM α := do
      count .runMetaMCalls
      ci'.runMetaM lctx act
    let names : NameContext := .ofLocalContext lctx ci.mctx
    let termKey (e : Expr) : TermKey := { expr := e, ppCtxHash := ppCtxHash }
    let ppCode (e : Expr) : AliasedHighlightM CodeWithInfos := do
      count .delaboratorCalls
      runMeta (ppCodeWithInfos e)
    let ppCodeAndFormat (e : Expr) : AliasedHighlightM (Highlighted × String) := do
      count .delaboratorCalls
      let ((code, fi), ngen) ← runMeta do
        let r ← ppCodeAndFormatWithInfos e
        pure (r, ← getNGen)
      let hl ← renderTagged none code
      let (fmt, annots) ← resolveFormatAnnotations fi.fmt fi.infos { ci' with ngen := ngen }
      pure (hl, formatDataToJson fmt annots)
    let renderTerm (e : Expr) : AliasedHighlightM (Highlighted × Option String) := do
      if doCollectFormat then
        let (hl, fmt) ← renderOrGetWithFormat (termKey e) names ppCodeAndFormat
        pure (hl, some fmt)
      else
        let hl ← renderOrGet (termKey e) names fun e => do
          renderTagged none (← ppCode e)
        pure (hl, none)

    for c in lctx.decls do
      let some decl := c
        | continue
      if decl.isAuxDecl || decl.isImplementationDetail then continue
      let ppProofs := pp.proofs.get? (← getOptions) |>.getD false
      let hyp ← withCategory .goalHypotheses do
        match decl with
        | .cdecl _index fvar name type _ _
        | .ldecl _index fvar name type _ true _ => -- the `true` means it's from `have`
          let type := names.typeOf? fvar |>.getD type
          cachedHypothesis { fvarId := fvar, type, value := none, ppCtxHash } names do
            let nk := (← exprKind ci lctx (fun _ => pure names) none (.fvar fvar)).map (·.1)
            let (tyStr, ppType) ← renderTerm type
            pure (⟨#[⟨nk.getD .unknown, name.toString⟩], tyStr, ppType⟩ : Highlighted.Hypothesis Highlighted)
        | .ldecl _index fvar name type val _ _ =>
          let type := names.typeOf? fvar |>.getD type
          let val ← runMeta <| instantiateMVars val
          cachedHypothesis { fvarId := fvar, type, value := some val, ppCtxHash } names do
            let nk := (← exprKind ci lctx (fun _ => pure names) none (.fvar fvar)).map (·.1)
            let tyDoc ← renderOrGetCodeWithInfos (termKey type) names ppCode
            let valDoc ←
              if !ppProofs && (← runMeta <| Meta.isProp type) then
                pure (.text "···")
              else renderOrGetCodeWithInfos (termKey val) names ppCode
            let tyValStr ← renderTagged none <| .append <| #[tyDoc].append <|
              if tyDoc.oneLine && valDoc.oneLine then #[.text " := ", valDoc]
              else #[.text " := \n", valDoc.indent]
            -- For let-bindings, skip format data (would need combined type+val format)
            pure ⟨#[⟨nk.getD .unknown, name.toString⟩], tyValStr, none⟩
      hyps := hyps.push hyp
    let (conclType, concl, ppConcl) ← withCategory .goalTargets do
      let conclType ← runMeta <| instantiateMVars mvDecl.type
      let (concl, ppConcl) ← renderTerm conclType
      pure (conclType, concl, ppConcl)
    let goal : Highlighted.Goal Highlighted := ⟨name, Meta.getGoalPrefix mvDecl, hyps, concl, ppConcl⟩
    if showsMVars ci.mctx names conclType then
      count .goalCacheUncached
    else
      count .goalCacheMisses
      modify fun st => { st with goals := st.goals.insert goalKey (.ofDecl mvDecl ci.mctx) goal }
    goalView := goalView.push goal
  pure goalView

def tacticInfoGoals
    (ci : ContextInfo) (aliasedEnv : AliasedEnv) (tacticInfo : TacticInfo)
    (startPos endPos : Compat.String.Pos)
    (before : Bool := false) :
    HighlightM (Array (Highlighted.Goal Highlighted) × Compat.String.Pos × Compat.String.Pos) := do
  let goals := if before then tacticInfo.goalsBefore else tacticInfo.goalsAfter
  let ci := {ci with mctx := if before then tacticInfo.mctxBefore else tacticInfo.mctxAfter}
  let goalView ← highlightGoals ci aliasedEnv goals

  return (goalView, startPos, endPos)

/--
Finds the tactic info for `stx`, which should be in the indicated span.

If found, returns the goals and the byte indices of the span.
-/
partial def findTactics'
    (stx : Syntax)
    (startPos endPos : Compat.String.Pos)
    (before : Bool := false)
    : HighlightM (Option (Array (Highlighted.Goal Highlighted) × Compat.String.Pos × Compat.String.Pos)) := do

  if let some res := (← readThe InfoTable).tacticInfo? stx then
    for (ci, tacticInfo, aliasedEnv) in res.reverse do
      if !before && !tacticInfo.goalsBefore.isEmpty && tacticInfo.goalsAfter.isEmpty then
        return some (#[], startPos, endPos)

      let goals := if before then tacticInfo.goalsBefore else tacticInfo.goalsAfter
      let ci := {ci with mctx := if before then tacticInfo.mctxBefore else tacticInfo.mctxAfter}
      if goals.isEmpty then continue
      let goalView ← highlightGoals ci aliasedEnv goals

      if !Output.inTacticState (← get).output goalView then
        return some (goalView, startPos, endPos)

  return none

/--
Finds all the tactic info for `stx`, which should be in the indicated span.

If found, returns the goals and the byte indices of the span.
-/
partial def findAllTactics'
    (stx : Syntax)
    (startPos endPos : Compat.String.Pos)
    (before : Bool := false)
    : HighlightM (Option (Array (Highlighted.Goal Highlighted) × Compat.String.Pos × Compat.String.Pos)) := do

  let mut found := #[]

  if let some res := (← readThe InfoTable).tacticInfo? stx then
    for (ci, tacticInfo, aliasedEnv) in res.reverse do
      if !before && !tacticInfo.goalsBefore.isEmpty && tacticInfo.goalsAfter.isEmpty then
        continue

      let goals := if before then tacticInfo.goalsBefore else tacticInfo.goalsAfter
      let ci := {ci with mctx := if before then tacticInfo.mctxBefore else tacticInfo.mctxAfter}
      if goals.isEmpty then continue
      let goalView ← highlightGoals ci aliasedEnv goals

      if !Output.inTacticState (← get).output goalView then
        found := found ++ goalView

  if found.isEmpty then return none
  else return some (found, startPos, endPos)

/--
Finds the proof state _after_ a single rewrite rule `stx` (one entry of a `rw`/`rewrite` rule list).
This gives each step of `rw [h₁, …, hₙ]` its own intermediate proof state.
-/
partial def rwRuleGoals
    (trees : Array AliasedInfoTree) (stx : Syntax) :
    HighlightM (Option (Array (Highlighted.Goal Highlighted) × Compat.String.Pos × Compat.String.Pos)) := do
  let some ruleStart := stx.getPos? (canonicalOnly := true)
    | return none
  for t in trees do
    for (ci, info) in infoIncludingSyntax t.tree stx do
      if let .ofTacticInfo ti := info then
        if let some regionStart := ti.stx.getPos? (canonicalOnly := true) then
          if let some regionEnd := ti.stx.getTailPos? (canonicalOnly := true) then
            if regionStart == ruleStart then
              return some (← tacticInfoGoals ci t.aliasedEnv ti regionStart regionEnd (before := false))
  return none

/-- Tactics which should show inner tactic scripts' states as well as the full final state -/
def compoundTacticKinds := Compat.wholeTacticStateKinds

partial def findTactics
    (trees : Array AliasedInfoTree) -- TODO: use the table instead of these
    (stx : Syntax)
    (before : Bool := false)
    : HighlightM (Option (Array (Highlighted.Goal Highlighted) × Compat.String.Pos × Compat.String.Pos)) :=
  withTraceNode `SubVerso.Highlighting.Code (fun x => pure m!"findTactics {stx} ==> {match x with | .error _ => "err" | .ok v => v.map (fun _ => "yes") |>.getD "no"}") <| do
  let some startPos := stx.getPos?
    | return none
  let some endPos := stx.getTailPos?
    | return none

  -- Blacklisted tactics. TODO: make into an extensible table.
  -- `;` is blacklisted  - no need to highlight states identically
  if stx matches .atom _ ";" then return none

  -- Place the initial proof state after the `by` token
  if stx matches .atom _ "by" then
    for t in trees do
      for i in infoIncludingSyntax t.tree stx |>.reverse do
        if not i.2.isOriginal then continue
        if let (_, .ofTacticInfo tacticInfo) := i then
          match tacticInfo.stx with
          | `(Lean.Parser.Term.byTactic| by%$tk $tactics)
          | `(Lean.Parser.Term.byTactic'| by%$tk $tactics) =>
            if tk == stx then
              let ts ← findTactics' tactics startPos endPos (before := true)
              -- Macro tactics that embed a `by` (e.g. `have h := by …`) record the byTactic's
              -- tacticSeq with the *enclosing* goal as its `goalsBefore`, so the `by` token here
              -- would be labelled with the surrounding state rather than the subproof's. Such an
              -- initial state just duplicates the state already shown by the enclosing region, so
              -- drop it: the nested `by` carries no state, but the subproof's own steps still do.
              if let some (goals, _) := ts then
                if Output.conclusionDuplicatesEnclosing (← get).output goals then
                  return none
              return ts
          | _ => continue

  -- Special handling for =>: show the _before state_
  if stx matches .atom _ "=>" then
    for t in trees do
      for i in infoIncludingSyntax t.tree stx |>.reverse do
        if not i.2.isOriginal then continue
        if let (ci, .ofTacticInfo tacticInfo) := i then
          if tacticInfo.stx.getKind == nullKind then
            if let some tacStx := tacticInfo.stx.getArgs.back? then
              if tacStx == stx then
                return some (← tacticInfoGoals ci t.aliasedEnv tacticInfo startPos endPos (before := true))

          match tacticInfo.stx with
          | `(Lean.Parser.Tactic.inductionAlt| $_lhs =>%$tk $rhs )
          | `(tactic| next $_* =>%$tk $rhs )
          | `(tactic| conv =>%$tk $rhs )
          | `(tactic| conv at $_ =>%$tk $rhs )
          | `(tactic| conv in $_:term =>%$tk $rhs )
          | `(tactic| case $_ $_* =>%$tk $rhs )
          | `(tactic| case' $_ $_* =>%$tk $rhs ) =>
            if tk == stx then
              return (← findTactics' rhs startPos endPos (before := true))
          | _ => continue

  -- Only show tactic output for the most specific source spans possible, with a few exceptions:
  -- * `simp` shows a single state for the whole `simp [...]`.
  -- * `rw`/`rewrite` show the final state via `findTactics'` below, *and* give each rewrite rule a
  --   state.
  -- * `intro`/`intros` (with possibly several binders) is one tactic, so the whole `intro h₁ … hₙ`
  --   shows the state after all the intros. Otherwise the "most specific span" rule would put the
  --   state on the last binder alone (and lose the first binder, whose info is bundled with the
  --   keyword).
  -- * `obtain`/`have`/`let`/`suffices`/`replace` are single tactics; their nested `by` would
  --   otherwise suppress the whole-tactic state, so they show the state *after* the tactic (with the
  --   subproof's steps nested inside).
  if stx.getKind ∉ compoundTacticKinds then
    if ← childHasTactics stx then return none

  if stx.getKind == ``Lean.Parser.Tactic.rwRule then
    return ← rwRuleGoals trees stx

  findTactics' stx startPos endPos (before := before)

partial def highlightLevel (u : TSyntax `level) : HighlightM Unit := do
  match u with
  | `(level|$n:num) =>
    emitToken u u.raw.getHeadInfo ⟨.levelConst n.getNat, toString n.getNat⟩
  | `(level|$x:ident) =>
    emitToken u u.raw.getHeadInfo ⟨.levelVar x.getId, toString x.getId⟩
  | `(level|_) =>
    emitToken u u.raw.getHeadInfo ⟨.levelVar .anonymous, toString "_"⟩
  | `(level|(%$s $l:level )%$e) =>
    emitToken u s.getHeadInfo ⟨.unknown, "("⟩
    highlightLevel l
    emitToken e e.getHeadInfo ⟨.unknown, ")"⟩
  | `(level|max%$tk $ls*) =>
    emitToken u tk.getHeadInfo ⟨.levelOp "max", "max"⟩
    for l in ls do
      highlightLevel l
  | `(level|imax%$tk $ls*) =>
    emitToken u tk.getHeadInfo ⟨.levelOp "imax", "imax"⟩
    for l in ls do
      highlightLevel l
  | `(level|$l1 +%$tk $n) =>
    highlightLevel l1
    emitToken u tk.getHeadInfo ⟨.levelOp "+", "+"⟩
    emitToken u n.raw.getHeadInfo ⟨.levelConst n.getNat, toString n.getNat⟩
  | _ => panic! s!"Unknown level syntax {u}"

def highlightUniverse (blame : Syntax) (tk : Syntax) (u : Option (TSyntax `level)) : HighlightM Unit := do
  let docs? ← findDocString? (← getEnv) blame.getKind
  emitToken blame tk.getHeadInfo ⟨.sort docs?, tk.getAtomVal⟩ -- TODO sort docs
  if let some u := u then highlightLevel u

private def matchAltTactic := Lean.Parser.Term.matchAlt Lean.Parser.Tactic.tacticSeq

/--
Recognizes tactic syntax with an arrow, where the whole area left of the arrow should be annotated
with the before-state of the RHS.
-/
def arrowLike? (stx : Syntax) : Option (Syntax × Syntax × Syntax) := do
  guard (stx.getKind ∈ arrKinds)
  let args := stx.getArgs
  let arrIdx := args.findIdx? (· matches .atom _ "=>")
  arrIdx.map fun i =>
    (mk (args.extract 0 i), args[i]!, mk (args.extract (i + 1) args.size))
where
  mk (args : Array Syntax) : Syntax :=
    if args.size = 1 then args[0]! else mkNullNode args
  arrKinds := [
    ``Lean.Parser.Tactic.Conv.conv,
    ``Lean.Parser.Tactic.Conv.convTactic,
    ``Lean.Parser.Tactic.Conv.convConvSeq,
    ``Lean.Parser.Tactic.Conv.nestedTactic,
    ``Lean.Parser.Term.matchAlt
  ]

/--
Get the goals before a piece of syntax.
-/
def beforeGoals (stx : Syntax) : HighlightM (Option (Array (Highlighted.Goal Highlighted))) := do
  if let some rstartPos := stx.getPos? then
    if let some rendPos := stx.getTailPos? then
      if let some (goals, _, _) ← findAllTactics' stx rstartPos rendPos (before := true) then
        return if !goals.isEmpty then some goals else none
  return none

def highlightArrowLike
    (trees : Array AliasedInfoTree)
    (lhs arr rhs : Syntax)
    (tactics : Bool)
    (hl : Array AliasedInfoTree → Bool → Option (Name × Compat.String.Pos) → Syntax → HighlightM Unit)
    (lookingAt : Option (Name × Compat.String.Pos) := none) :
    HighlightM Unit := do
  let mut lhsTactics := tactics
  let rhsGoals ← beforeGoals rhs

  if let some goals := rhsGoals then
    if let some startPos := lhs.getPos? then
      if let some endPos := arr.getTailPos? then
        HighlightM.openTactic goals startPos endPos
        lhsTactics := false

  hl trees lhsTactics lookingAt lhs
  hl trees lhsTactics lookingAt arr
  hl trees tactics lookingAt rhs

partial def highlightImport (stx : Syntax) : HighlightM Unit :=
  go ((stx.getKind, ·) <$> stx.getPos?) stx
where
  go (lookingAt : Option (Name × Compat.String.Pos)) (stx : Syntax) : HighlightM Unit :=
    match stx with
    | .atom i x => do
      withTraceNode `SubVerso.Highlighting.Code (fun _ => pure m!"Keyword while looking at {lookingAt}") do
      if let some (name, pos) := lookingAt then
        let docs ← findDocString? (← getEnv) name
        let occ := some s!"{name}-{pos}"
        emitToken stx i ⟨.keyword (some name) occ docs, x⟩
      else
        emitToken stx i ⟨.keyword none none none, x⟩
    | .ident i str x _ => emitToken stx i ⟨.moduleName x, str.toString⟩
    | .node _ _ args => args.forM (go lookingAt)
    | .missing => pure () -- TODO emit unhighlighted string

-- Special cases for highlighting. These are a separate function because the nested syntax/normal
-- pattern match was causing Lean to work very, very hard to compile the pattern match
def highlightSpecial
    (trees : Array AliasedInfoTree)
    (stx : Syntax)
    (tactics : Bool)
    (hl : Array AliasedInfoTree → Bool → Option (Name × Compat.String.Pos) → Syntax → HighlightM Unit)
    (lookingAt : Option (Name × Compat.String.Pos) := none) :
    HighlightM Unit := do
  -- Highlight things like conv => specially
  if let some (lhs, arr, rhs) := arrowLike? stx then
    highlightArrowLike trees lhs arr rhs tactics hl (lookingAt := lookingAt)
    return
  match stx with
  | `($e.%$tk$field:ident) =>
      withTraceNode `SubVerso.Highlighting.Code (fun _ => pure m!"Highlighting projection {e} {tk} {field}") do
      hl trees tactics none e
      if let some ⟨pos, endPos⟩ := tk.getRange? then
        emitToken stx tk.getHeadInfo <| .mk (.delim none none none) <| Compat.String.Pos.extract (← getFileMap).source pos endPos
      else
        emitString' "."
      hl trees tactics none field
  | `(term|Type%$s $u) | `(term|Sort%$s $u) =>
    highlightUniverse stx s (some u)
  | `(term|Type%$s) | `(term|Prop%$s) =>
    highlightUniverse stx s none
  | `(Lean.Parser.Tactic.inductionAlt|$lhs* =>%$arr $rhs) =>
    let mut lhsTactics := tactics
    -- Get the before state of the RHS
    let rhsGoals ← beforeGoals rhs

    -- Special handling for cases/induction alternatives. When there's one alt prior to =>, show the
    -- tactic state for the whole LHS including the =>; if there's more than one, show each separately
    -- and let the arrow be handled by the arrow code.
    if h : lhs.size = 1 then
      have : 0 < 1 := by apply Nat.le_refl
      let lhs := lhs[0]'(by simp [*])
      -- Use the before state of the RHS for the entire LHS
      if let some goals := rhsGoals then
        if let some startPos := lhs.raw.getPos? then
          if let some endPos := arr.getTailPos? then
            HighlightM.openTactic goals startPos endPos
            lhsTactics := false

      hl trees lhsTactics none lhs
      hl trees lhsTactics none arr
    else
      for l in lhs do
        if let some startPos := l.raw.getPos? then
          if let some endPos := l.raw.getTailPos? then
            -- Starting in Lean 4.14, each case/tactic alt gets its own TacticInfo. This will
            -- highlight them appropriately. Older Lean versions will have less information here.
            for t in trees do
              let i := infoIncludingSyntax t.tree l
              for (ci, i) in i do
                if let .ofTacticInfo ti := i then
                  if ti.stx.getKind == nullKind then
                    let preArr := i.stx[0]
                    if preArr.getKind == nullKind && preArr[0] == l then
                      let (goals, _, _) ← tacticInfoGoals ci t.aliasedEnv ti startPos endPos (before := true)
                      if !goals.isEmpty then
                        HighlightM.openTactic goals startPos endPos
                        lhsTactics := false
        hl trees lhsTactics none l

      -- Use the RHS start goals for the arrow
      if let some goals := rhsGoals then
        if let some startPos := arr.getPos? then
          if let some endPos := arr.getTailPos? then
          HighlightM.openTactic goals startPos endPos
          hl trees false none arr
      else hl trees tactics none arr


    hl trees tactics none rhs
  | _ => hl trees tactics lookingAt stx

/--
These atoms will not be considered punctuation.
-/
def isSymbolicKeyword (s : String) : Bool :=
  s == ":=" || s == "=>" || s == "↦" || s == "←" || s == "@" || s == ":" ||
  s == "⊢" || s == "|" ||
  (!s.isEmpty && s.all (· == '.'))

/--
Whether `c` is a paired-delimiter (bracket) character. Note that `«` `»` are *not* brackets because
they are name-escaping syntax.
-/
def isBracketChar (c : Char) : Bool :=
  "()[]{}⟨⟩⦃⦄⟦⟧⟪⟫‹›⌊⌋⌈⌉".contains c

/--
Whether `c` is a mathematical alphabetic letter: a script, fraktur, double-struck, bold, italic, or
sans-serif letter from the Mathematical Alphanumeric Symbols block, or one of the script/fraktur/
double-struck letterlike forms (`ℬ`, `ℰ`, `ℱ`, `ℋ`, `ℐ`, `ℒ`, `ℳ`, `ℛ`, `ℓ`, `℘`, `ℕ`, `ℝ`, …) that
live in the Letterlike Symbols block. `Char.isAlpha` only recognizes ASCII letters, so these
must be matched explicitly.
-/
def isMathematicalLetter (c : Char) : Bool :=
  let v := c.toNat
  -- Mathematical Alphanumeric Symbols, letters & Greek (the digits at 0x1D7CE–0x1D7FF are excluded)
  (0x1D400 ≤ v && v ≤ 0x1D7CB) ||
    -- script/fraktur/double-struck letters carved out into the Letterlike Symbols block
    "ℬℰℱℋℐℒℳℛℯℊℴℓ℘ℂℍℕℙℚℝℤℨℭℌℑℜ".contains c

/--
Characters that may decorate a bracket atom alongside its bracket character(s). Some brackets
combine a bracket character with other characters:
* a letter (ASCII or mathematical) — a user `notation` like `foo[ … ]` or `𝒜[ … ]` produces a
  bracket-like `foo[`/`𝒜[` token;
* `#` — `#[` (array) and `#v[` (`Vector`);
* `%` — `%[` (list cons-notation);
* `'` — `]'` (`getElem` with a proof, `xs[i]'h`);
* `!`/`?` — brackets such as `{! … !}`.
-/
def isBracketExtra (c : Char) : Bool :=
  c.isAlpha || isMathematicalLetter c || c == '#' || c == '%' || c == '\'' || c == '!' || c == '?'

/-- Whether `c` is an item-separator character. -/
def isSeparatorChar (c : Char) : Bool := c == ',' || c == ';'

/--
Whether `c` is an operator character: an ASCII operator symbol, or a Unicode *mathematical symbol*
that Lean uses to build operators. This is deliberately a set of operator-like *symbols*, not
letter-like notation: script/fraktur/blackboard letters (`𝒫`, `ℬ`, …) and Greek letters are not
operators, so an atom containing them stays `.unknown` rather than being assumed to be an operator.

This is a partial, heuristic characterization.
-/
def isOperatorChar (c : Char) : Bool :=
  -- ASCII operator symbols
  "!%&*+-/<=>?^|~:.".contains c ||
    -- arrows: short, long, wavy/squiggly, hooked, tailed, two-headed, up/down, harpoons, and the
    -- category-theory functor arrows
    "→←↔↦↤↣↢↪↩↠↞⟶⟵⟷⟸⟹⟺⟼⟻⟽⟾⟿⇒⇐⇔⇉⇇⇈⇊⇛⇚↑↓↕⇑⇓⇕↥↧↟↡⟰⟱⇀↼⇁↽⇌⇋⥤⥥↝↜⇝⇜⤳↭⇿⤇⤆".contains c ||
    -- logic, relation, set, and algebraic operator symbols, plus superscript/subscript operator
    -- signs (so e.g. the `⁻` in `⁻¹` is an operator character)
    "∘∧∨¬±∓×÷∣∥≤≥≠≡≃≅≈∼≪≫∈∉∋⊆⊂⊇⊃∪∩∖⊔⊓⊕⊗⊙⊖⊞⊠⋆∗∙⬝•⋄⋅⁺⁻⁼₊₋₌".contains c

/--
Whether `c` is a subscript or superscript letter, digit, or sign. These decorate operators (e.g.
the `ₗ` in `→ₗ`, the `ᵇ` in `→ᵇ`, or the `¹` in `⁻¹`) but are never operators on their own.
-/
def isSubOrSuperscript (c : Char) : Bool :=
  let v := c.toNat
  v == 0xB2 || v == 0xB3 || v == 0xB9 ||      -- ² ³ ¹
    (0x2B0 ≤ v && v ≤ 0x2FF) ||               -- spacing modifier letters: ʰ ʲ ˡ ʳ ˢ ˣ ʸ …
    (0x1D2C ≤ v && v ≤ 0x1DBF) ||             -- phonetic-extension super/subscript letters: ᵃ ᵇ ᶜ ᵢ ᵣ …
    (0x2070 ≤ v && v ≤ 0x209C) ||             -- superscripts & subscripts block: ⁰ ⁻ ⁿ … ₀ ₋ ₓ …
    v == 0x2C7C                               -- ⱼ

/--
Lexically classifies a symbolic atom that `identKind` did not resolve to a constant-like term (e.g.
`ℕ` in Mathlib), meaning that no elaboration info matches its exact span.

This is a best-effort heuristic based on the characters in the atom. An atom made entirely of
separator characters is a separator. A bracket must contain at least one bracket character, with
every character being a bracket or a bracket extra (so `#[`, `%[`, and `]'` count). An operator must
contain at least one operator character, with every character being an operator, subscript, or
superscript (so a decorated operator like `→ₗ` or `→ᵇ` counts, but a bare letter-like symbol such as
`𝒫` does not). Anything else stays `.unknown` rather than being assumed to be an operator.
-/
def atomKind (name : Option Name) (occ : Option String) (docs : Option String) (s : String) : Token.Kind :=
  if s.isEmpty then .unknown
  else if s.all isSeparatorChar then .separator name occ docs
  else if s.any isBracketChar && s.all (fun c => isBracketChar c || isBracketExtra c) then
    .bracket name occ docs
  else if s.any isOperatorChar && s.all (fun c => isOperatorChar c || isSubOrSuperscript c) then
    .operator name occ docs
  else .unknown

def nestedTacticKinds := Compat.keepNestedStateKinds

partial def highlight'
    (trees : Array AliasedInfoTree)
    (stx : Syntax)
    (tactics : Bool)
    (lookingAt : Option (Name × Compat.String.Pos) := none) :
    HighlightM Unit :=
  withTraceNode `SubVerso.Highlighting.Code (fun _ => pure m!"Highlighting {stx}") do
  let mut tactics := tactics
  if tactics then
    if let some (tacticInfo, startPos, endPos) ← findTactics trees stx then
      -- Drop a region that would just duplicate an enclosing region's state at its tail (e.g. the
      -- closing `]` of a `rw`, nested in a tactic region with the same final state).
      unless Output.tailDuplicatesOpen (← get).output tacticInfo endPos do
        HighlightM.openTactic tacticInfo startPos endPos
        -- Tactic regions are normally leaves, so disable further search in the subtree. The
        -- exceptions are not leaves and keep their nested states:
        -- * `rw`/`rewrite`: each rewrite rule nests its own intermediate state inside the region.
        -- * `obtain`/`have`/`let`/`suffices`/`replace`: a `… by …`/`… := by …` discharges a goal with
        --   a nested `by` block, whose states should stay nested inside the whole-tactic region.
        unless stx.getKind ∈ nestedTacticKinds do
          tactics := false
  highlightSpecial trees stx tactics (lookingAt := lookingAt) fun trees tactics lookingAt => fun
    | .missing => pure () -- TODO emit unhighlighted string
    | .ident _ _ .anonymous _ =>
      -- If the anonymous identifier occurs, it's because it was a fallback for an optional
      -- identifier (e.g. in `have`) and the user didn't write it.
      pure ()
    | stx@(.ident i _ x _) =>
        withTraceNode `SubVerso.Highlighting.Code (fun _ => pure m!"Identifier {x}") do
        match x.eraseMacroScopes with
        | .str (.str _ _) _ =>
          match stx.identComponents (nFields? := some 1) with
          | [y, field] =>
            withTraceNode `SubVerso.Highlighting.Code (fun _ => pure m!"Perhaps a field? {y} {field}") do
            if (← infoExists (← readThe InfoTable) trees field) then
              withTraceNode `SubVerso.Highlighting.Code (fun _ => pure m!"Yes, a field!") do
              highlight' trees y tactics
              emitToken' <| fakeToken (.delim none none none) "."
              -- Manually bump the last-seen position so we don't double-print the dot.
              -- The source info for `y` has an erroneous trailing tail pos of `0`,
              -- so we use `tailPos?` since it can't have trailing whitespace anyway
              setLastPos <| Compat.String.Pos.next (← getFileMap).source <$> y.getTailPos?
              highlight' trees field tactics
            else
              withTraceNode `SubVerso.Highlighting.Code (fun _ => pure m!"Not a field.") do
              let k ← identKind trees ⟨stx⟩
              withTraceNode `SubVerso.Highlighting.Code (fun _ => pure m!"Identifier token for {stx} is {repr k}") do
              emitToken stx i ⟨k, x.toString⟩
          | _ =>
            let k ← identKind trees ⟨stx⟩
            withTraceNode `SubVerso.Highlighting.Code (fun _ => pure m!"Identifier token for {stx} is {repr k}") do
            emitToken stx i ⟨k, x.toString⟩
        | _ =>
          let k ← identKind trees ⟨stx⟩
          withTraceNode `SubVerso.Highlighting.Code (fun _ => pure m!"Identifier token for {stx} is {repr k}") do
          emitToken stx i ⟨k, x.toString⟩
    | stx@(.atom i x) =>
      withTraceNode `SubVerso.Highlighting.Code (fun _ => pure m!"Keyword while looking at {lookingAt}") do
      let docs ← match lookingAt with
        | none => pure none
        | some (n, _) => findDocString? (← getEnv) n
      let name := lookingAt.map (·.1)
      let occ := lookingAt.map fun (n, pos) => s!"{n}-{pos}"
      -- A core delimiter (e.g. `:=` or `=>`) is always a `.delim`, regardless of any elaboration
      -- info that happens to match its span.
      if isSymbolicKeyword x then
        emitToken stx i ⟨.delim name occ docs, x⟩
      else
      let k ← identKind trees ⟨stx⟩
      -- A wildcard / hole `_` is indicated separately from a variable to allow separate styling.
      if x == "_" then
        let (ty, tyFmt) := match k with
          | .var _ ty tyFmt => (ty, tyFmt)
          | .withType ty => (ty, none)
          | _ => ("", none)
        emitToken stx i ⟨.wildcard ty tyFmt, x⟩
      else
      -- Whether the atom is keyword-shaped: ASCII-alphabetic, or `#` followed by a letter.
      let isKeyword :=
        match Compat.String.Pos.get? x 0 with
        | some '#' =>
          match Compat.String.Pos.get? x ((0 : Compat.String.Pos) + '#') with
          | some c => c.isAlpha
          | _ => false
        | some c => c.isAlpha
        | _ => false
      match k with
      | .sort docs? =>
        withTraceNode `SubVerso.Highlighting.Code (fun _ => pure m!"Sort") do
          emitToken stx i ⟨.sort docs?, x⟩
      | .unknown =>
        -- `identKind` didn't match this to an identifier, so it's not something akin to Mathlib's
        -- `ℕ`; no elaboration info matches its exact span. Classify it lexically:
        --  * a `·` with no semantic info is a proof-focus bullet — a delimiter (the `·` that *does*
        --    resolve, an anonymous-function placeholder like `(· + 1)`, keeps its kind below);
        --  * `atomKind` classifies punctuation (separator/bracket/operator), and notably a
        --    bracket-like atom such as `foo[` wins over the keyword heuristic even though it starts
        --    with a letter;
        --  * a remaining alphabetic or `#`-prefixed atom is a `.keyword`.
        match atomKind name occ docs x with
          | .unknown =>
            if !x.isEmpty && x.all (· == '·') then emitToken stx i ⟨.delim name occ docs, x⟩
            else if isKeyword then emitToken stx i ⟨.keyword name occ docs, x⟩
            else emitToken stx i ⟨.unknown, x⟩
          | k => emitToken stx i ⟨k, x⟩
      | _ =>
        -- A keyword-shaped atom (e.g. `instance`) can resolve span-exact to a generated declaration
        -- name — anonymous instances get a synthesized name whose info covers the `instance` token.
        -- Keep it a `.keyword` rather than rendering it as that constant. A non-keyword atom that
        -- resolved (Mathlib's `ℕ`, or a `·` placeholder) keeps its semantic kind.
        if isKeyword then emitToken stx i ⟨.keyword name occ docs, x⟩
        else
          withTraceNode `SubVerso.Highlighting.Code (fun _ => pure m!"Resolved atom is {repr k}") do
            emitToken stx i ⟨k, x⟩
    | stx@(.node _ `Lean.Parser.Command.versoCommentBody _) =>
      if let some endPos := Compat.getTrailingTailPos? stx then
        fillMissingSourceUpTo endPos
      else
        logErrorAt stx m!"Failed to get source range for Verso docs `{stx}`"
    | stx@(.node _ `Lean.Parser.Module.import _) =>
      highlightImport stx
    | .node _ `str #[.atom i string] =>
      withTraceNode `SubVerso.Highlighting.Code (fun _ => pure m!"String") do
      if let some s := Syntax.decodeStrLit string then
        emitToken stx i ⟨.str (some s) false, string⟩
      else
        emitToken stx i ⟨.unknown, string⟩
    | .node _ `char #[.atom i c] =>
      withTraceNode `SubVerso.Highlighting.Code (fun _ => pure m!"Char") do
      if let some ch := Syntax.decodeCharLit c then
        emitToken stx i ⟨.char ch, c⟩
      else
        emitToken stx i ⟨.unknown, c⟩
    | .node _ `num #[.atom i n] | .node _ `scientific #[.atom i n] =>
      withTraceNode `SubVerso.Highlighting.Code (fun _ => pure m!"Numeral") do
        let (ty?, tyFmt?) ← literalType trees stx
        emitToken stx i ⟨.num ty? tyFmt?, n⟩
    | .node _ ``Lean.Parser.Command.docComment _
    | .node _ ``Lean.Parser.Command.moduleDoc _ =>
      withTraceNode `SubVerso.Highlighting.Code (fun _ => pure m!"Doc comment") do
      -- A doc comment is one token of unhighlighted source, whether its contents are Markdown or
      -- Verso markup, so its span is all that matters here.
      if let .original leading pos _ _ := stx.getHeadInfo then
        if let .original _ _ trailing endPos := stx.getTailInfo then
          emitToken stx (.original leading pos trailing endPos)
            ⟨.docComment, Compat.String.Pos.extract (← getFileMap).source pos endPos⟩
          return
      emitString' (stx.reprint.getD "")
    | .node _ ``Lean.Parser.Term.dotIdent #[dot@(.atom i _), name@(.ident i' _ x _)] =>
      withTraceNode `SubVerso.Highlighting.Code (fun _ => pure m!"Dotted identifier") do
      match i, i' with
      | .original leading pos _ _, .original _ _ trailing endPos =>
        let info := .original leading pos trailing endPos
        emitToken stx info ⟨← identKind trees ⟨stx⟩, s!".{x.toString}"⟩
      | _, _ =>
        highlight' trees dot tactics
        highlight' trees name tactics
    | .node _ k@``Lean.Parser.Term.anonymousCtor #[opener@(.atom oi l), children@(.node _ _ contents), closer@(.atom ci r)] => do
      if let some tk ← anonCtorKind trees stx then
        emitToken stx oi ⟨tk, l⟩
        for child in contents do
          match child with
          | .atom commaInfo "," =>
            emitToken stx commaInfo ⟨tk, ","⟩
          | _ =>
            highlight' trees child tactics
        emitToken stx ci ⟨tk, r⟩
      else
        let pos := stx.getPos?
        highlight' trees opener tactics (lookingAt := pos.map (k, ·))
        highlight' trees children tactics (lookingAt := pos.map (k, ·))
        highlight' trees closer tactics (lookingAt := pos.map (k, ·))
    | .node _ `choice alts =>
      withTraceNode `SubVerso.Highlighting.Code (fun _ => pure m!"Choice node with {alts.size} alternatives") do
      -- Arbitrarily select one of the alternatives found by the parser. Otherwise, quotations of
      -- let-bindings with antiquotations as the bound variable leads to doubled bound variables,
      -- because the parser emits a choice node in the quotation. And it's never correct to show
      -- both alternatives!
      if h : alts.size > 0 then
        highlight' trees alts[0]  tactics
    | .node .none `hygieneInfo #[.ident (.original leading pos trailing endPos) s .anonymous ..] =>
      emitString leading.startPos trailing.stopPos (leading.toString ++ s.toString ++ trailing.toString)
    | stx@(.node _ k children) =>
      -- `interpolatedStrKind`/`interpolatedStrLitKind` are abbreviations whose *values* are the node
      -- kinds, so they're compared with `==` rather than matched as name-literal patterns.
      if k == interpolatedStrKind then
        withTraceNode `SubVerso.Highlighting.Code (fun _ => pure m!"Interpolated string") do
        -- An interpolated string (e.g. the argument of `s!"abc {x}"`) is a sequence of literal
        -- chunks (`interpolatedStrLitKind` atoms, each including its enclosing `"`/`{`/`}`
        -- delimiters) interleaved with the interpolated terms. So in `s!"foo {bar} baz"` the chunk
        -- tokens are `"foo {` and `} baz"`. Highlight each chunk as a string literal flagged as an
        -- interpolation; the per-chunk decoded value is meaningless, so the kind carries `none`. The
        -- interpolated terms (and the inner whitespace, which is their trivia) are highlighted
        -- recursively.
        for child in children do
          match child with
          | .node _ k' #[.atom i str] =>
            if k' == interpolatedStrLitKind then
              emitToken child i ⟨.str none true, str⟩
            else
              highlight' trees child tactics
          | _ =>
            highlight' trees child tactics
      else if (`Lean.Doc.Syntax).isPrefixOf k then
        if let some endPos := Compat.getTrailingTailPos? stx then
          fillMissingSourceUpTo endPos
        else
          logErrorAt stx m!"Failed to get source range for Verso docs `{stx}`"
      else
        withTraceNode `SubVerso.Highlighting.Code (fun _ => pure m!"Other node, kind {k}, with {children.size} children") do
        let pos := stx.getPos?
        -- A `null` node is an anonymous grouping (`sepBy`, `optional`, `many`, …) with no production
        -- identity of its own. Attributing its children to the meaningless `null` kind produces
        -- useless names/occurrences (e.g. a separator `,` tagged `null-30970`), so let them inherit
        -- the surrounding `lookingAt` instead.
        let childLookingAt := if k == nullKind then lookingAt else pos.map (k, ·)
        for child in children do
          highlight' trees child tactics (lookingAt := childLookingAt)

def sortSuppress (nss : List Name) : List Name :=
  nss.toArray.qsort (fun x y => x.components.length > y.components.length) |>.toList

/--
Assigns alias tables to messages by source position.

Messages get the table of the first info tree whose root syntax contains their start position.
Messages that start outside the root syntax of every tree get empty alias tables.
-/
def messagesWithAliases (fileMap : FileMap) (trees : Array AliasedInfoTree) (messages : Array Message) :
    Array AliasedMessage := Id.run do
  if messages.isEmpty then return #[]
  let mut roots := #[]
  for t in trees do
    if let some rng := (infoTreeRootSyntax? t.tree).bind (·.getRange?) then
      roots := roots.push (fileMap.toPosition rng.start, fileMap.toPosition rng.stop, t.aliasedEnv.aliases)
  let mut out := #[]
  for message in messages do
    let root? := roots.find? fun (start, stop, _) =>
      !message.pos.before start && message.pos.notAfter stop
    out := out.push { message, aliases := (root?.map (·.2.2)).getD {} }
  return out

/--
Computes the aliased environment of each command's info tree and pairs the tree with it. Binders at
source ranges in `binderIds` get the variable IDs recorded there. Returns the binder IDs after the
last tree.
-/
def aliasTrees (binderIds : BinderIds) (trees : Array (Option Lean.Elab.InfoTree)) :
    TermElabM (Array (Option AliasedInfoTree) × BinderIds) := do
  let fileMap ← getFileMap
  let env ← getEnv
  return (trees.mapM (Option.mapM (AliasedInfoTree.ofTree fileMap env))).run binderIds |>.run

/--
Pairs each message with the alias table of the command that produced it.

Pass the `trees` and `binderIds` that the commands were highlighted with. Highlighting a message with
its table then gives its variables the IDs that they have in the highlighted commands.
-/
def aliasMessages (binderIds : BinderIds) (trees : Array (Option Lean.Elab.InfoTree))
    (messages : Array Message) : TermElabM (Array AliasedMessage) := do
  let (trees, _) ← aliasTrees binderIds trees
  return messagesWithAliases (← getFileMap) (trees.filterMap id) messages

/--
Highlights `stx` like `highlight`. Binders at source ranges in `binderIds` get the variable IDs
recorded there, so section variables get the IDs of their `variable` commands. Returns `binderIds`
with the binders of `trees` added.
-/
def highlightWithBinderIds (binderIds : BinderIds) (stx : Syntax) (messages : Array Message)
    (trees : PersistentArray Lean.Elab.InfoTree)
    (suppressNamespaces : List Name := [])
    (collectFormat : Bool := false) : TermElabM (Highlighted × BinderIds) := do
  let fileMap ← getFileMap
  let (trees, binderIds) ← aliasTrees binderIds (trees.toArray.map some)
  let trees := trees.filterMap id

  let st ← HighlightState.ofMessages stx (messagesWithAliases fileMap trees messages)

  let infoTable : InfoTable := .ofInfoTrees trees
  let sigCache ← IO.mkRef {}
  let ctxt := {
    definitionsPossible := true,
    includeUnparsed := false,
    suppressNamespaces := sortSuppress suppressNamespaces,
    collectFormat,
    sigCache
  }
  let ((), {output := output, ..}) ← withCommandEnv trees stx (highlight' trees stx true)
    |>.run ctxt |>.run infoTable |>.run st
  pure (.fromOutput output, binderIds)

def highlight (stx : Syntax) (messages : Array Message)
    (trees : PersistentArray Lean.Elab.InfoTree)
    (suppressNamespaces : List Name := [])
    (collectFormat : Bool := false) : TermElabM Highlighted :=
  Prod.fst <$> highlightWithBinderIds {} stx messages trees suppressNamespaces collectFormat

/--
Produces a `Highlighted` value corresponding to `stx`, including any unparsed
regions of the source lying within its span.

Any segments of `stx` that failed to parse are drawn from the source given by
the active file map. By default, assumes that `stx` corresponds to the range
`stx.getPos?` to `stx.getTrailingTailPos?`; use `startPos?` and `endPos?` to
override these.
-/
def highlightIncludingUnparsed (stx : Syntax) (messages : Array Message)
    (trees : PersistentArray Lean.Elab.InfoTree)
    (suppressNamespaces : List Name := [])
    (startPos? endPos? : Option Compat.String.Pos := none)
    (collectFormat : Bool := false) : TermElabM Highlighted := do
  let fileMap ← getFileMap
  let trees := AliasedInfoTree.ofEachTree fileMap (← getEnv) trees.toArray

  let startPos? := startPos? <|> stx.getPos?
  let endPos? := endPos? <|> Internal.getTrailingOrTailPos? stx

  let st ← HighlightState.ofMessages stx (messagesWithAliases fileMap trees messages) startPos? endPos?

  let infoTable : InfoTable := .ofInfoTrees trees

  let doHighlight : HighlightM Unit := withCommandEnv trees stx do
    highlight' trees stx true
    if let some endPos := endPos? then
      fillMissingSourceUpTo endPos

  let sigCache ← IO.mkRef {}
  let ctxt := {
    definitionsPossible := true,
    includeUnparsed := true,
    suppressNamespaces := sortSuppress suppressNamespaces,
    collectFormat,
    sigCache
  }
  let ((), {output := output, ..}) ← doHighlight.run ctxt |>.run infoTable |>.run st
  pure <| .fromOutput output

/--
Highlights commands that follow earlier ones, given the binder IDs of the earlier commands, and
returns the binder IDs after the last command.

The commands of a block can be highlighted in consecutive groups, one call for each group. The
results are those of one `highlightMany` call over the whole block when each call:

* gets the binder IDs that the previous call returned, or `{}` for the block's first group,
* gets `includeUnparsed := true`,
* has a region from the end of the previous group's last syntax to the end of its own last syntax,
* gets only the messages that start in its region.

The first group's region starts at the block's start, and the last group's region ends at the
block's end. A message that starts where one region ends belongs to the next region. Otherwise, the
parameters are as in `highlightMany`.
-/
def highlightManyWithBinderIds (binderIds : BinderIds) (stxs : Array Syntax)
    (messages : Array Message)
    (trees : Array (Option Lean.Elab.InfoTree))
    (suppressNamespaces : List Name := [])
    (collectFormat := false)
    (includeUnparsed := false)
    (startPos? endPos? : Option Compat.String.Pos := none) :
    TermElabM (Array Highlighted × BinderIds) := do
  let fileMap ← getFileMap
  let (trees, binderIds) ← aliasTrees binderIds trees
  let trees' := trees.filterMap id
  let infoTable : InfoTable := .ofInfoTrees trees'
  let blame := mkNullNode stxs
  let startPos? := startPos? <|> blame.getPos?
  let endPos? := endPos? <|> Internal.getTrailingOrTailPos? blame
  let st ← HighlightState.ofMessages blame (messagesWithAliases fileMap trees' messages) startPos? endPos?

  if trees.size ≠ stxs.size then throwError "Mismatch: got {trees.size} info trees and {stxs.size} syntaxes"
  let sigCache ← IO.mkRef {}
  let ctxt := {
    definitionsPossible := true,
    includeUnparsed,
    suppressNamespaces := sortSuppress suppressNamespaces,
    collectFormat,
    sigCache
  }
  let act : HighlightM (Array Highlighted) := do
    let mut hls := #[]
    for (t, stx) in trees.zip stxs do
      hls := hls.push (← go t stx)
    if includeUnparsed then
      if let some e := endPos? then
        fillMissingSourceUpTo e
        let tail ← modifyGet fun (st : HighlightState) =>
          (Highlighted.fromOutput st.output, { st with output := [] })
        if hls.isEmpty then
          hls := #[tail]
        else
          hls := hls.modify (hls.size - 1) (· ++ tail)
    pure hls
  let (hls, _) ← act.run ctxt |>.run infoTable |>.run st
  pure (hls, binderIds)
where
  go t stx : HighlightM Highlighted := withCurrHeartbeats do
    ((← read).sigCache.set {} : IO _)
    let trees := Option.map (#[·]) t |>.getD #[]
    let _ ← withCommandEnv trees stx (highlight' trees stx true)
    if (← read).includeUnparsed then
      if let some e := Internal.getTrailingOrTailPos? stx then
        fillMissingSourceUpTo e
    -- A message that found nothing to annotate in its own command becomes a point at the command's
    -- end.
    if let some e := Internal.getTrailingOrTailPos? stx then
      emitPointsBefore ((← getFileMap).toPosition e)
    modifyGet fun (st : HighlightState) =>
      let st := st.resetCache
      (Highlighted.fromOutput st.output, { st with output := [] })

/--
Highlights a sequence of syntaxes, each with its own info tree. Typically used for highlighting a
module, where each command has its own corresponding tree.

Each tree has its own alias table. A message is rendered with the table of the tree whose root
syntax contains the message's start position.

When `includeUnparsed` is `true`, source text within the highlighted region that is not covered by
the given syntaxes (e.g. text skipped by parse-error recovery) is included verbatim in the output.
Such text is attributed to the syntax that follows it, and text after the final syntax to the final
one. `startPos?` and `endPos?` delimit the region, defaulting to the span of the syntaxes.
-/
def highlightMany (stxs : Array Syntax) (messages : Array Message)
    (trees : Array (Option Lean.Elab.InfoTree))
    (suppressNamespaces : List Name := [])
    (collectFormat := false)
    (includeUnparsed := false)
    (startPos? endPos? : Option Compat.String.Pos := none) : TermElabM (Array Highlighted) :=
  (·.1) <$> highlightManyWithBinderIds {} stxs messages trees suppressNamespaces collectFormat
    includeUnparsed startPos? endPos?


/--
One segment of a module: the header or a single command, together with the messages whose start
positions lie in its source span. A region runs from the segment's start to the next source span's
start. A segment without a source span receives no messages. EOI ordinarily has no region, so
messages at the end of the file belong to the final command. A header without tokens also has no
source span. A header has tokens when it contains a `module`, `prelude`, or `import` keyword. Trailing
comments belong to the next segment.
-/
structure ModuleSegment where
  messages : Array AliasedMessage
  region? : Option (Compat.String.Pos × Compat.String.Pos)
deriving Inhabited

/--
Splits a module into source spans and distributes its messages among them. Segment 0 is the
header and segment `i + 1` is command `i`. Each region runs from its segment's start position to
the next region's start, with the first region widened to the start of the file and the last
running to the end of the file. Every message lands in exactly one segment. When no segment has
tokens, the end-of-input item owns the whole file's region, so its messages are still rendered.
-/
def moduleSegments (fileMap : FileMap) (result : Compat.Frontend.FrontendResult)
    (messages : Array AliasedMessage) : Array ModuleSegment := Id.run do
  let starts := result.syntax.map fun stx =>
    if stx.isOfKind ``Parser.Command.eoi then none else stx.getPos?
  let sorted := messages.map (fun m => (leanPosToUtf8Pos fileMap m.message.pos, m)) |>.qsort (·.1 < ·.1)
  let mut segments : Array ModuleSegment := starts.map fun _ =>
    { messages := #[], region? := none }
  let mut msgIdx := 0
  -- The index and region start of the segment whose end is not yet known. Its slot in `segments`
  -- is filled in when the next region's start is found: that start is the region's end, and the
  -- sorted messages before it are the segment's messages. The first region begins at the start of
  -- the file.
  let mut prev? : Option (Nat × Compat.String.Pos) := none
  for i in [0:segments.size] do
    let some start := starts[i]! | continue
    if let some (prev, prevStart) := prev? then
      let mut msgs := #[]
      while msgIdx < sorted.size do
        let (pos, msg) := sorted[msgIdx]!
        unless pos < start do break
        msgs := msgs.push msg
        msgIdx := msgIdx + 1
      segments := segments.set! prev { messages := msgs, region? := some (prevStart, start) }
      prev? := some (i, start)
    else
      prev? := some (i, ⟨0⟩)
  -- A file whose only tokens belong to the end-of-input item has no other segment to render its
  -- messages, so that item owns the whole file.
  if prev?.isNone then
    prev? := some (segments.size - 1, ⟨0⟩)
  if let some (prev, prevStart) := prev? then
    segments := segments.set! prev {
      messages := sorted.extract msgIdx sorted.size |>.map (·.2),
      region? := some (prevStart, Compat.String.endPos fileMap.source) }
  return segments

/--
Highlights a sequence of syntaxes, each with its own info tree. Typically used for highlighting a
module, where each command has its own corresponding tree.

Each command has its own alias table, which is built from all of the command's trees. Messages from
the whole module are pooled, and each message is attributed to the command that contains its start
position, so a message is rendered exactly once, on the code it points at, even when a different
command produced it. Each message is rendered with the alias table of the command that produced it.
Header messages are rendered with an empty alias table.
-/
def highlightFrontendResult (result : Compat.Frontend.FrontendResult)
    (suppressNamespaces : List Name := []) (collectFormat := false)
    (timings? : Option (IO.Ref Timings) := none) :
    TermElabM (Array Highlighted) := do
  let fileMap ← getFileMap
  let env ← getEnv
  let sigCache := ← IO.mkRef {}
  let ctxt : Context := {
    definitionsPossible := true,
    includeUnparsed := false,
    suppressNamespaces := sortSuppress suppressNamespaces,
    collectFormat,
    sigCache,
    timings?
  }
  let (segments, infoTable, itemTrees) ← (withCategory .setup do
    IO.lazyPure fun _ => Id.run <| StateT.run' (s := ({} : BinderIds)) do
      let mut itemTrees : Array (Array AliasedInfoTree) := #[]
      let mut allMessages : Array AliasedMessage :=
        Compat.messageLogArray result.headerMessages |>.map fun message => ({ message, aliases := {} } : AliasedMessage)
      for item in result.items do
        let trees := item.info.toArray
        let aliasedEnv ← AliasedEnv.ofTrees fileMap env trees
        itemTrees := itemTrees.push (trees.map fun tree => { tree, aliasedEnv })
        allMessages := allMessages ++ (Compat.messageLogArray item.messages).map fun message => { message, aliases := aliasedEnv.aliases }
      let segments := moduleSegments fileMap result allMessages
      let infoTable : InfoTable := .ofInfoTrees itemTrees.flatten
      return (segments, infoTable, itemTrees) : ReaderT Context TermElabM _).run ctxt

  let mut hls := #[]

  let segmentState (stx : Syntax) (seg : ModuleSegment) : TermElabM HighlightState :=
    match seg.region? with
    | some (start, stop) =>
      HighlightState.ofMessages stx seg.messages (startPos? := some start) (endPos? := some stop)
    | none => HighlightState.ofMessages stx seg.messages

  let ((), headerSt) ← (do
      let _ ← highlight' #[] result.headerSyntax true
      flushSegment segments[0]!) |>.run ctxt |>.run infoTable |>.run
    (← segmentState result.headerSyntax segments[0]!)
  hls := hls.push (Highlighted.fromOutput headerSt.output)

  for idx in [0:result.items.size] do
    let cmd := result.items[idx]!
    let st ← segmentState cmd.commandSyntax segments[idx + 1]!
    sigCache.set {}
    let (hl, _) ← go cmd itemTrees[idx]! segments[idx + 1]! |>.run ctxt |>.run infoTable |>.run st
    hls := hls.push hl

  return hls
where
  go (res : Compat.Frontend.FrontendItem) (trees : Array AliasedInfoTree) (seg : ModuleSegment) := do
    let _ ← withCommandEnv trees res.commandSyntax (highlight' trees res.commandSyntax true)
    flushSegment seg
    modifyGet fun (st : HighlightState) => (Highlighted.fromOutput st.output, {st with output := []})
  /--
  Opens and closes the segment's remaining messages at its end. A message can begin where the
  segment's tokens end, such as a parse error at the end of the file, and span opening is otherwise
  driven by token emission.
  -/
  flushSegment (seg : ModuleSegment) : HighlightM Unit := do
    if let some (_, stop) := seg.region? then
      openUntil ((← getFileMap).toPosition stop)
      closeUntil stop

def highlightProofState (ci : ContextInfo) (goals : List MVarId)
    (trees : PersistentArray Lean.Elab.InfoTree)
    (suppressNamespaces : List Name := []) (collectFormat := false) :
    TermElabM (Array (Highlighted.Goal Highlighted)) := do
  let trees := trees.toArray
  let aliasedEnv := Id.run <| (AliasedEnv.ofTrees (← getFileMap) (← getEnv) trees).run' {}
  let infoTable : InfoTable := .ofInfoTrees (trees.map fun tree => { tree, aliasedEnv })
  let sigCache ← IO.mkRef {}
  let ctxt := {
    definitionsPossible := false,
    includeUnparsed := false,
    suppressNamespaces := sortSuppress suppressNamespaces,
    collectFormat,
    sigCache
  }
  let (hlGoals, _) ← highlightGoals ci aliasedEnv goals |>.run ctxt |>.run infoTable |>.run .empty
  pure hlGoals


def highlightMessage (message : Message)
    (suppressNamespaces : List Name := []) (collectFormat := false)
    (aliases? : Option AliasTable := none) :
    TermElabM Highlighted.Message := do
  let sigCache ← IO.mkRef {}
  let ctxt : Context := {
    definitionsPossible := false,
    includeUnparsed := false,
    suppressNamespaces := sortSuppress suppressNamespaces,
    collectFormat,
    sigCache
  }
  let aliases ← match aliases? with
    | some aliases => pure aliases
    | none => do
      let key :=
        mixHash (hash message.fileName) <|
        mixHash (hash (message.pos.line, message.pos.column)) <|
        hash (← message.data.toString)
      pure { scope := .num `_msg key.toNat : AliasTable }
  let (contents, _) ← messageContents message |>.run aliases |>.run ctxt |>.run {} |>.run .empty
  let severity : Highlighted.Span.Kind :=
    match message.severity with
    | .error => .error
    | .warning => .warning
    | .information => .info
  return { severity, contents }
