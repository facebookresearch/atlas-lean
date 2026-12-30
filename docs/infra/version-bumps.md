# Lean and Mathlib bumps

ATLAS builds on fixed versions of Lean, Mathlib, CSLib and Physlib. In a *bump*, a maintainer
moves all four together to the next final release `vX.Y.Z` they have all tagged, never a
release candidate. To update your own pull request after one, go to
[Contributors and agents](#contributors-and-agents); the rest is for the bump's owner.

The new pins miss `ci.yml`'s cache: the first CI build is cold and can approach its
360-minute limit. Changes on `main` can conflict or fail on the new toolchain.

## Who

One bump owner per release (maintainer or their agent, keeping a warm
build—about 45 minutes cold on 48 cores); a maintainer decides landing. Keep
the PR draft or hold a change request until step 6 so it cannot land early.

## Steps

1. **Start on the RC.** Once Lean, Mathlib and CSLib tag `vX.Y.0-rc1`, build
   and fix on a preview branch that must never merge (if Physlib lacks a matching tag, keep
   its current pin and skip `PhyslibExt`).
2. **Pre-land compatible fixes** (explicit arguments, qualified names, binder
   type ascriptions, `noncomputable`) as ordinary PRs to `main` to shrink the
   bump diff.
3. **Open the bump** once every pinned dependency tags `vX.Y.Z`, unless the
   [weekly workflow](github-ci.md#when-each-workflow-runs) has already opened it. Its first
   commit must be the unchanged output of
   `python3 scripts/bump/pinned_bump.py prepare vX.Y.Z`; put remaining fixes in later commits.
   Follow the [Lean pull-request graph
   rules](../contributing/working.md#say-how-a-pull-request-touches-the-graph),
   including Mathlib-credited rows.
4. **Keep it close to `main`.** Merge `main` in, never rebase, so that the
   first commit stays exactly what `pinned_bump.py` produced:

   ```sh
   git fetch origin main
   python3 scripts/bump/bump_branch.py status                 # how far behind, what conflicts
   python3 scripts/bump/bump_branch.py merge-main --adjacent  # merge, resolve, commit
   ```

   Resolve other conflicts manually (`git add`, `git commit`), re-run any bump
   fixers (e.g. rename scripts; `main` can bring back old names), and build
   (`bump_branch.py breakage <build log>` lists candidate `main` PRs; see
   `scripts/bump/bump_branch.py`). Fix, commit, push.
5. **Warm CI early, and keep it warm.** Dispatch `bump-cache.yml` from `main`
   with the PR number and the head you reviewed:

   ```sh
   gh workflow run bump-cache.yml --repo facebookresearch/atlas-lean --ref main \
     -f pull-request=<number> -f head-sha=<full head SHA>
   ```

   Runs `main`'s guard and builds on a 64-core runner, saving under `ci.yml`'s
   key (`.github/workflows/bump-cache.yml`). Dispatch once the head passes
   `guard` (cold build, about 50 minutes) and leave the branch alone until it
   finishes (timeouts save checkpoints resumable only for the same head).
   Re-dispatch after each merge of `main`. Once a warm-up reports `Saved`,
   re-run the bump PR's required checks. Dispatch last for the exact head that will land.
6. **Land** in a [maintainers' batch](merging.md#how-prs-merge) right after a
   merge of `main` whose required checks passed, once the final dispatch
   reports `Saved` or `Already warm` and the bump's required checks are green.
   If `main` conflicts first, repeat step 4.
7. **After merge,** failing PRs wait for authors to merge `main` and fix; post
   common fixes on the bump PR.

## Contributors and agents

While a bump awaits landing, you can build its head in a separate worktree. A worktree does
not isolate it: unless the bump is your own, build it only
[where no secret is reachable](../../.agents/skills/atlas-security/SKILL.md), or wait until it
lands.

Once it has merged, merge `main` into your branch. If you built the bump, copy that build's
`.lake` (`cp -a --reflink=auto`) so only changes rebuild; otherwise
[build your checkout](../using-atlas-lean.md#building-a-checkout) as usual. PRs whose CI ran
before the bump must merge `main` and re-run CI before landing.
