import Lake
open Lake DSL
open System (FilePath)

-- Minimal compatibility infrastructure to make this file cross-compatible with more Lean/Lake versions
namespace Compat

open Lean Elab Command in
#eval show CommandElabM Unit from do
  let env ← getEnv
  let useOldBind := mkIdent `useOldBind
  elabCommand <| ← `(def $useOldBind := !$(quote <| env.contains `Lake.buildFileUnlessUpToDate'))

open Lean Elab Command in
#eval show CommandElabM Unit from do
  let env ← getEnv
  let oldMixArray := `Lake.BuildJob.mixArray
  let useOld := (env.contains oldMixArray) && !Linter.isDeprecated env oldMixArray
  let useOldMixArray := mkIdent `useOldMixArray
  elabCommand <| ← `(def $useOldMixArray := $(quote useOld))


open Lean Elab Command in
-- Compatibility shims related to hashing and tracing
#eval show CommandElabM Unit from do
  let env ← getEnv
  if env.contains `Lake.BuildTrace.ofHash then
    elabCommand <| ← `(def $(mkIdent `traceOfHash) (hash : Lake.Hash) : Lake.BuildTrace := .ofHash hash)
  else
    elabCommand <| ← `(def $(mkIdent `traceOfHash) (hash : Lake.Hash) : Lake.BuildTrace := .fromHash hash)


-- Compatibility shims for older Lake (where logging was manual) and
-- newer Lake (where it isn't). Necessary from Lean 4.8.0 and up.
open Lean Elab Command in
#eval show CommandElabM Unit from do
  let env ← getEnv
  let m := mkIdent `m
  if !env.contains `Lake.logStep || Linter.isDeprecated env `Lake.logStep then
    elabCommand <| ← `(def $(mkIdent `logStep) [Pure $m] (message : String) : $m Unit := pure ())
  else
    elabCommand <| ← `(def $(mkIdent `logStep) := @Lake.logStep)
  if !env.contains `Lake.logInfo || Linter.isDeprecated env `Lake.logStep then
    elabCommand <| ← `(def $(mkIdent `logInfo) [Pure $m] (message : String) : $m Unit := pure ())
  else
    elabCommand <| ← `(def $(mkIdent `logInfo) := @Lake.logInfo)


open Lean Elab Command Term in
#eval show CommandElabM Unit from do
  let ty ← liftTermElabM do
    let e ← elabTerm (← `(fun (lib : Lake.LeanLib) => lib.modules.fetch)) none
    let t ← Meta.inferType e
    Meta.ppExpr t
  let ty := toString ty
  if ty == "LeanLib → FetchM (Job (Array Lake.Module))" then
    elabCommand <| ← `(def $(mkIdent `getMods) (lib : LeanLib) : FetchM (Array Lake.Module) := do return ← (← lib.modules.fetch).await)
  else if ty == "LeanLib → FetchM (Array Lake.Module)" then
    elabCommand <| ← `(def $(mkIdent `getMods) (lib : LeanLib) : FetchM (Array Lake.Module) := lib.modules.fetch)
  else if ty == "LeanLib → IndexBuildM (Array Lake.Module)" then
    elabCommand <| ← `(def $(mkIdent `getMods) (lib : LeanLib) : IndexBuildM (Array Lake.Module) := lib.modules.fetch)
  else throwError "Didn't recognize type of lib.modules.fetch to define compatibility shim for 'getMods': {ty}"

-- Defines `buildJsonFile`, which builds a JSON file that is saved in Lake's artifact cache when
-- that is enabled. The file is always present at its path in the build directory.
open Lean Elab Command in
#eval show CommandElabM Unit from do
  let env ← getEnv
  -- Only the module facet for newer Lake versions uses this definition
  if env.contains `Lake.buildFileUnlessUpToDate' then
    let buildJsonFile := mkIdent `buildJsonFile
    if env.contains `Lake.buildArtifactUnlessUpToDate then
      -- The artifact cache is consulted only for the job's current package
      elabCommand <| ← `(def $buildJsonFile (pkg : Lake.Package) (file : System.FilePath) (build : Lake.JobM PUnit) : Lake.JobM Unit :=
        Lake.withCurrPackage pkg <| discard <| Lake.buildArtifactUnlessUpToDate file build (text := true) (ext := "json") (restore := true))
    else
      elabCommand <| ← `(def $buildJsonFile (_pkg : Lake.Package) (file : System.FilePath) (build : Lake.JobM PUnit) : Lake.JobM Unit :=
        discard <| Lake.buildFileUnlessUpToDate' (text := true) file build)

-- Defines `fetchSetupJson`, which fetches the JSON form of a module's setup. The setup lists the
-- artifacts of the module's imports, which are in Lake's artifact cache when that is enabled.
-- The JSON is `none` on toolchains that find imports through `LEAN_PATH` alone.
open Lean Elab Command in
#eval show CommandElabM Unit from do
  let env ← getEnv
  -- Only the module facet for newer Lake versions uses this definition
  if env.contains `Lake.buildFileUnlessUpToDate' then
    let fetchSetupJson := mkIdent `fetchSetupJson
    if env.contains `Lake.setupServerModule then
      elabCommand <| ← `(def $fetchSetupJson (mod : Lake.Module) : Lake.FetchM (Lake.Job (Option Lean.Json)) := do
        let path ← IO.FS.realPath mod.leanFile
        return (← Lake.setupServerModule mod.name.toString path none).map (some <| Lean.toJson ·))
    else
      elabCommand <| ← `(def $fetchSetupJson (_mod : Lake.Module) : Lake.FetchM (Lake.Job (Option Lean.Json)) :=
        pure (Lake.Job.pure none))

-- Defines `fetchImportsTrace`, which fetches the combined trace of all artifacts of a module's
-- transitive imports, including server oleans (docstrings) and the IR of private imports. The
-- extractor loads these, but they can change while the module's own olean stays the same, and the
-- server setup job does not provide a proper trace. The trace is `none` on toolchains without
-- `importAllArts`.
open Lean Elab Command in
#eval show CommandElabM Unit from do
  let env ← getEnv
  -- Only the module facet for newer Lake versions uses this definition
  if env.contains `Lake.buildFileUnlessUpToDate' then
    let fetchImportsTrace := mkIdent `fetchImportsTrace
    if env.contains `Lake.Module.importAllArts && env.contains `Lake.Module.transImports &&
        env.contains `Lake.Job.getTrace && env.contains `Lake.Job.mixArray then
      elabCommand <| ← `(def $fetchImportsTrace (mod : Lake.Module) : Lake.FetchM (Lake.Job (Option Lake.BuildTrace)) := do
        let imports ← (← mod.transImports.fetch).await
        let importsJob := Lake.Job.mixArray (traceCaption := s!"{mod.name}:highlighted imports")
          (← imports.mapM (·.importAllArts.fetch))
        importsJob.mapM (sync := true) fun _ => pure (some importsJob.getTrace))
    else
      elabCommand <| ← `(def $fetchImportsTrace (_mod : Lake.Module) : Lake.FetchM (Lake.Job (Option Lake.BuildTrace)) :=
        pure (Lake.Job.pure none))
end Compat

def nightly? (version : String) : Option (Nat × Nat × Nat) := do
  let [_, date] := version.splitOn "-nightly-"
    | none
  let [y, m, d] := date.splitOn "-"
    | none
  return (← y.toNat?, ← m.toNat?, ← d.toNat?)

def release? (version : String) : Option (Nat × Nat × Option Nat) := do
  if let [v, rc] := version.splitOn "-rc" then
    if let [_four, major, minor] := v.splitOn "." then
      return (← major.toNat?, ← minor.toNat?, some (← rc.toNat?))
  if let [_four, major, minor] := version.splitOn "." then
    return (← major.toNat?, ← minor.toNat?, none)
  none

/--
Do precompiled modules work in the current Lean version and operating system?

Precompiled modules give a performance boost to elaboration-time code that manipulates SubVerso's
data structures, so it's useful to enable them. However, they do not work properly on macOS prior to Lean
version 4.20.

Precompilation has not been thoroughly tested on older nightly releases, so it is disabled for nightlies
prior to 2026.
-/
def supportsPrecompile (version : String) : Bool :=
  if let some (y, _m, _d) := nightly? version then
    y ≥ 2026
  else if let some (major, _minor, rc?) := release? version then
    -- lean4#6063
    !System.Platform.isOSX || (major > 20 || (major == 20 && rc?.isNone))
  else
    false

open Lean Elab Command in
#eval show CommandElabM Unit from do
  let fieldExists := (← getEnv).contains `Lake.Package.leanOptions
  elabCommand <| ← `(def $(mkIdent `leanOptionsExists) : Bool := $(quote fieldExists))

-- End compatibility infrastructure

open Lean Elab Command in
#eval show CommandElabM Unit from do
  try
    _ ← Lean.getOptionDecl `experimental.module
    elabCommand (← `(def $(mkIdent `supportsModuleSystem) := true))
  catch
  | _ =>
    elabCommand (← `(def $(mkIdent `supportsModuleSystem) := false))

-- Old Lean doesn't have `leanOptions` field
meta if leanOptionsExists then
  package «subverso» where
    precompileModules := false -- supportsPrecompile Lean.versionString
    leanOptions := if supportsModuleSystem then #[⟨`experimental.module, true⟩] else #[]
else
  package «subverso» where
    precompileModules := false -- supportsPrecompile Lean.versionString

lean_lib SubVerso where
  srcDir := "src"
  roots := #[`SubVerso]

@[default_target]
lean_exe «subverso-tests» where
  root := `Tests
  supportInterpreter := true

@[default_target]
lean_exe «subverso-internal-tests» where
  root := `InternalTests
  supportInterpreter := true

@[default_target]
lean_exe «subverso-extract-mod» where
  root := `ExtractModule
  supportInterpreter := true

@[default_target]
lean_exe «subverso-helper» where
  root := `Helper
  supportInterpreter := true

@[default_target]
lean_exe «subverso-normalize» where
  root := `NormalizeModule

meta if Compat.useOldBind then
  module_facet highlighted mod : FilePath := do
    let ws ← getWorkspace
    let some extract ← findLeanExe? `«subverso-extract-mod»
      | error "The subverso-extract-mod executable was not found"

    let exeJob ← extract.exe.fetch
    let modJob ← mod.olean.fetch
    let suppNS := (← IO.getEnv "SUBVERSO_SUPPRESS_NAMESPACES").getD ""

    let buildDir := ws.root.buildDir
    let hlFile := mod.filePath (buildDir / "highlighted") "json"
    let nsFile := buildDir / "highlighted" / s!"ns-{hash suppNS}"

    exeJob.bindAsync fun exeFile exeTrace =>
      modJob.bindSync fun _oleanPath modTrace => do
        let nsTrace ← buildFileUnlessUpToDate nsFile (Compat.traceOfHash (.ofString suppNS)) do
          IO.FS.createDirAll (buildDir / "highlighted")
          IO.FS.writeFile nsFile suppNS
        let depTrace := mixTrace exeTrace (mixTrace modTrace nsTrace)
        let trace ← buildFileUnlessUpToDate hlFile depTrace do
          Compat.logStep s!"Exporting highlighted source file JSON for '{mod.name}'"
          proc {
            cmd := exeFile.toString
            args := #["--suppress-namespaces", nsFile.toString, mod.name.toString, hlFile.toString]
            env := ← getAugmentedEnv
          }
        pure (hlFile, trace)

else
  module_facet highlighted mod : FilePath := do
    let ws ← getWorkspace

    let exeJob ← «subverso-extract-mod».fetch
    let modJob ← mod.olean.fetch
    let setupJob ← Compat.fetchSetupJson mod
    let importsJob ← Compat.fetchImportsTrace mod
    let suppNS := (← IO.getEnv "SUBVERSO_SUPPRESS_NAMESPACES").getD ""

    let buildDir := ws.root.buildDir
    let hlFile := mod.filePath (buildDir / "highlighted") "json"
    let nsFile := buildDir / "highlighted" / s!"ns-{hash suppNS}"
    let setupFile := mod.filePath (buildDir / "highlighted-setup") "json"

    exeJob.bindM fun exeFile =>
      modJob.bindM fun oleanFile =>
        importsJob.bindM fun importsTrace? =>
          setupJob.mapM fun setup? => do
            -- Every module's job writes the same namespace file, so it's trace can be independent of
            -- the module's content. This prevents builds from clobbering each other.
            setTrace (Compat.traceOfHash (.ofString suppNS))
            buildFileUnlessUpToDate' (text := true) nsFile do
              IO.FS.createDirAll (buildDir / "highlighted")
              IO.FS.writeFile nsFile suppNS

            -- Rebuild when the SubVerso executable, the module's source, or the compiled module
            -- changes. Changes to the source code that don't change the olean must also be reflected
            -- in semantically-highlighted source, so the Lean file is important here.
            addTrace (← computeTrace exeFile)
            addTrace (← computeTrace (TextFilePath.mk mod.leanFile))
            addTrace (← computeTrace oleanFile)
            addTrace (← computeTrace (TextFilePath.mk nsFile))
            -- Rebuild when an imported module's artifacts change. Hovers show imported docstrings,
            -- which live in server oleans that can change while this module's olean does not.
            if let some importsTrace := importsTrace? then
              addTrace importsTrace

            Compat.buildJsonFile mod.pkg hlFile do
              let mut args := #["--suppress-namespaces", nsFile.toString, mod.name.toString, hlFile.toString]
              if let some setup := setup? then
                IO.FS.createDirAll (setupFile.parent.getD buildDir)
                IO.FS.writeFile setupFile setup.compress
                args := #["--setup", setupFile.toString] ++ args
              proc {
                cmd := exeFile.toString
                args
                env := ← getAugmentedEnv
              }
            pure hlFile

meta if Compat.useOldMixArray then
  library_facet highlighted lib : FilePath := do
    let ws ← getWorkspace
    let mods ← Compat.getMods lib
    let moduleJobs ← BuildJob.mixArray <| ← mods.mapM (fetch <| ·.facet `highlighted)
    let buildDir := ws.root.buildDir
    let hlDir := buildDir / "highlighted"
    moduleJobs.bindSync fun () trace => do
      pure (hlDir, trace)
else
  library_facet highlighted lib : FilePath := do
    let ws ← getWorkspace
    let mods ← Compat.getMods lib
    let moduleJobs ← Job.mixArray <$> mods.mapM (·.facet `highlighted |>.fetch)
    moduleJobs.mapM fun () => do
      let buildDir := ws.root.buildDir
      let hlDir := buildDir / "highlighted"
      pure hlDir

meta if Compat.useOldMixArray then
  package_facet highlighted pkg : FilePath := do
    let ws ← getWorkspace
    let libs := pkg.leanLibs
    let exes := pkg.leanExes.map (·.toLeanLib)
    let libJobs ← BuildJob.mixArray <| ← (libs ++ exes).mapM (fetch <| ·.facet `highlighted)
    let buildDir := ws.root.buildDir
    let hlDir := buildDir / "highlighted"
    libJobs.bindSync fun () trace => do
      Compat.logInfo s!"Highlighted code written to '{hlDir}'"
      pure (hlDir, trace)
else
  package_facet highlighted pkg : FilePath := do
    let ws ← getWorkspace
    let libs := pkg.leanLibs
    let exes := pkg.leanExes.map (·.toLeanLib)
    let libJobs ← Job.mixArray <$> ((libs ++ exes).mapM fun x => x.facet `highlighted |>.fetch)

    libJobs.mapM fun () => do
      let buildDir := ws.root.buildDir
      let hlDir := buildDir / "highlighted"
      Compat.logInfo s!"Highlighted code written to '{hlDir}'"
      pure hlDir

open Lean in
/-- Compute the orphaned modules in a library:
modules that appear under the glob `R.*` for some library root `R`
but are not imported by any library root.

Orphaned modules break `precompileModules` on some toolchains (lean4#14326). -/
library_facet orphanMods lib : Array Name := do
  let mods ← Compat.getMods lib
  let modNames := mods.foldl (init := NameSet.empty) (·.insert ·.name)
  let mut orphans := #[]
  for root in lib.config.roots do
    orphans ← show IO _ /- needed to catch IO.Error -/ from do
      try
        StateT.run' (s := orphans) do
          Glob.submodules root |>.forEachModuleIn lib.srcDir fun m => do
            unless modNames.contains m do
              modify (·.push m)
          get
      catch
        -- thrown by `forEachModuleIn` on roots with no corresponding directory
        | .noFileOrDirectory .. => return orphans
        | e => throw e
  return .pure orphans
