#!/usr/bin/env bash
# Checks that the `highlighted` facet notices when only an imported declaration's docstring changes.
#
# Usage: ci/test-imported-docstrings.sh MODULES
#
# MODULES is `true` or `false`, and says whether the test project uses module system files. With
# the module system, docstrings live in `.olean.server` files, so editing one can leave the
# importing module's `.olean` unchanged.
#
# `Lib` reaches `Lib.Core` only through `Lib.Bridge`, which re-exports it. Editing the docstring
# leaves `Lib.Bridge`'s artifacts unchanged too, so the test fails if only direct imports are traced.
#
# The test project is created in `.builds/imported-docstrings`, with the repository's Lean
# toolchain. It runs once with Lake's artifact cache disabled and once with it enabled.

set -euo pipefail

modules="${1:?MODULES must be true or false}"

repo="$(cd "$(dirname "$0")/.." && pwd)"
project="$repo/.builds/imported-docstrings"

fail() {
  echo "::error title=Imported docstring test::$1" >&2
  exit 1
}

# Prints the docstring of the `doubleIt` token in the highlighted JSON for `Lib`.
query_docs() {
  local json
  json="$(lake query +Lib:highlighted)"
  python3 - "$json" <<'PY'
import json, sys
tokens = json.load(open(sys.argv[1]))["data"]["tokens"].values()
print(next(t["kind"]["const"]["docs"] for t in tokens if t.get("content") == "doubleIt").strip())
PY
}

run_case() {
  local cache="$1" first second third
  echo "Imported docstring test (module system: $modules, artifact cache: $cache)"

  rm -rf "$project"
  mkdir -p "$project/Lib"
  cp "$repo/lean-toolchain" "$project/"
  cd "$project"

  export LAKE_ARTIFACT_CACHE="$cache"
  export LAKE_CACHE_DIR="$project/cache"

  {
    echo 'import Lake'
    echo 'open Lake DSL'
    echo 'require subverso from "../.."'
    if [ "$modules" = true ]; then
      echo 'package proj where'
      echo '  leanOptions := #[⟨`experimental.module, true⟩]'
    else
      echo 'package proj'
    fi
    echo 'lean_lib Lib'
  } > lakefile.lean

  if [ "$modules" = true ]; then
    printf 'module\npublic import Lib.Bridge\npublic def useIt (n : Nat) : Nat := doubleIt n\n' > Lib.lean
    printf 'module\npublic import Lib.Core\n' > Lib/Bridge.lean
    printf 'module\n/-- Original documentation. -/\npublic def doubleIt (n : Nat) : Nat := n * 2\n' > Lib/Core.lean
  else
    printf 'import Lib.Bridge\ndef useIt (n : Nat) : Nat := doubleIt n\n' > Lib.lean
    printf 'import Lib.Core\n' > Lib/Bridge.lean
    printf '/-- Original documentation. -/\ndef doubleIt (n : Nat) : Nat := n * 2\n' > Lib/Core.lean
  fi

  first="$(query_docs)"
  sed 's/Original documentation/Updated documentation/' Lib/Core.lean > Lib/Core.new
  mv Lib/Core.new Lib/Core.lean
  second="$(query_docs)"
  # Varying a traced option that the output doesn't depend on forces a fresh extraction.
  third="$(SUBVERSO_SUPPRESS_NAMESPACES=UnusedProbeNamespace query_docs)"

  echo "Initial: $first"
  echo "After editing only the imported docstring: $second"
  echo "Forced extraction: $third"

  [ "$first" = 'Original documentation.' ] || fail "Unexpected initial docstring: $first"
  [ "$third" = 'Updated documentation.' ] || fail "Unexpected docstring after forced extraction: $third"
  [ "$second" = "$third" ] ||
    fail "Highlighted JSON kept the old imported docstring (artifact cache: $cache)"

  # Nothing changed, so the JSON must be reused. The extractor's setup file is written only when the
  # extractor runs, on toolchains that have one.
  local setup=.lake/build/highlighted-setup/Lib.json
  if [ -e "$setup" ]; then
    rm "$setup"
    SUBVERSO_SUPPRESS_NAMESPACES=UnusedProbeNamespace lake query +Lib:highlighted > /dev/null
    if [ -e "$setup" ]; then
      fail "The extractor ran again although nothing changed (artifact cache: $cache)"
    fi
  fi
}

run_case false
run_case true

echo "Imported docstring test passed"
