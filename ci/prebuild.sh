#!/usr/bin/env bash
# Builds the test projects under their own toolchains, several at the same time.
#
# Usage: ci/prebuild.sh
#
# The (project, toolchain) pairs come from ci/test-projects.sh. Each pair gets a build root of its
# own under $SUBVERSO_CI_PREBUILD (default: .prebuild in the repository), in the layout of
# `.builds`. Build roots of other pairs are deleted.
#
# At most $SUBVERSO_CI_PREBUILD_JOBS pairs build at the same time. When it is unset, all pairs build at
# the same time. Pairs start in batches of that size, in the order of ci/test-projects.sh.
#
# Every build is stopped $SUBVERSO_CI_PREBUILD_MINUTES minutes (default: 45) after the script starts,
# so that a stalled build still leaves the logs of every pair and the job time to save the ones that
# built. A pair that would start after that is reported as stopped without being started.
#
# The test driver must be built first, with `lake build subverso-tests`.

set -euo pipefail

cd "$(dirname "$0")/.."
prebuild="${SUBVERSO_CI_PREBUILD:-.prebuild}"
minutes="${SUBVERSO_CI_PREBUILD_MINUTES:-45}"
deadline=$(($(date +%s) + minutes * 60))

targets="$(bash ci/test-projects.sh)"

projects=()
toolchains=()
names=()
while read -r project toolchain; do
  projects+=("$project")
  toolchains+=("$toolchain")
  names+=("$project-${toolchain##*:}")
done <<< "$targets"

batch_size="${SUBVERSO_CI_PREBUILD_JOBS:-${#names[@]}}"
if ! [ "$batch_size" -ge 1 ] 2>/dev/null; then
  echo "::error title=Prebuild::SUBVERSO_CI_PREBUILD_JOBS must be a positive number, got '$batch_size'"
  exit 2
fi

mkdir -p "$prebuild"
for root in "$prebuild"/*/; do
  [ -d "$root" ] || continue
  keep=false
  for name in "${names[@]}"; do
    if [ "$(basename "$root")" = "$name" ]; then keep=true; fi
  done
  if [ "$keep" = false ]; then
    echo "Deleting the unused build root $root"
    rm -rf "$root"
  fi
done

logs="$(mktemp -d)"
failed=0
first=0
while [ "$first" -lt "${#names[@]}" ]; do
  last=$((first + batch_size))
  if [ "$last" -gt "${#names[@]}" ]; then last="${#names[@]}"; fi

  pids=()
  for ((i = first; i < last; i++)); do
    remaining=$((deadline - $(date +%s)))
    if [ "$remaining" -le 0 ]; then
      echo "The time limit passed before this pair started" > "$logs/${names[$i]}.log"
      (exit 142) &
    else
      SUBVERSO_TEST_BUILD_ROOT="$prebuild/${names[$i]}" \
        perl -e 'alarm shift; exec @ARGV or die "exec: $!\n"' "$remaining" \
        lake env .lake/build/bin/subverso-tests prepare "${projects[$i]}" "${toolchains[$i]}" \
        > "$logs/${names[$i]}.log" 2>&1 < /dev/null &
    fi
    pids+=("$!")
  done

  for ((i = first; i < last; i++)); do
    status=0
    wait "${pids[$((i - first))]}" || status=$?
    echo "::group::Prebuild ${names[$i]} (exit code $status)"
    cat "$logs/${names[$i]}.log"
    echo "::endgroup::"
    if [ "$status" -ne 0 ]; then
      if [ "$status" -eq 142 ]; then
        reason="was stopped at the time limit of $minutes minutes"
      else
        reason="failed with exit code $status"
      fi
      echo "::warning title=Prebuild ${names[$i]}::The prebuild $reason"
      failed=1
    fi
  done

  first="$last"
done
exit "$failed"
