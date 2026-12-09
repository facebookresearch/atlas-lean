# Lean and Mathlib bumps

ATLAS pins Lean, Mathlib, CSLib and Physlib to one final release, `vX.Y.Z`,
that all four have tagged.

A bump touches many files, so `main` keeps conflicting with it, and new code on
`main` keeps failing on the new toolchain. No saved build matches the new pins
(`ci.yml` keys its cache on `lean-toolchain` and `lake-manifest.json`): the
v4.36.0 bump's only complete CI build took 316 minutes, against a 360-minute
limit.

## When

Lean releases about monthly. Mathlib and CSLib have tagged each release within
a day, Physlib some days later, and Physlib tags no release candidates. `guard`
accepts only a forward move to a final release that every pinned dependency
has tagged, so the bump lands once the last of them has tagged it.

## Who

Each release has one bump owner: a maintainer, or an agent working for one, on
a machine that keeps a warm build of the bump branch (a cold build of every
library takes about 45 minutes on 48 cores). A maintainer decides when it
lands. An approved bump that is not a draft can land at once, so keep it a
draft, or hold a change request on it, until step 6.

## Steps

1. **Start on the release candidate.** When Lean, Mathlib and CSLib have tagged
   `vX.Y.0-rc1`, build ATLAS on them in a preview branch that is never merged,
   and fix what fails. If Physlib has no matching tag yet, leave it at the
   current release and skip `PhyslibExt`.

2. **Land fixes that build on both toolchains.** Many fixes also build on the
   current toolchain: explicit arguments, fully qualified names, type
   ascriptions on binders, `noncomputable`. Send them to `main` as ordinary
   pull requests. Each one that merges is a file the bump no longer touches.

3. **Open the bump** when every pinned dependency has tagged `vX.Y.Z`. Commit
   the output of `python3 scripts/bump/pinned_bump.py prepare vX.Y.Z`
   unchanged, so that `guard` accepts it, and put the remaining fixes in later
   commits. A bump is a Lean pull request and runs no sync, but it updates the
   graph for the declarations it renames, moves, removes or restates, and the
   rows of the Mathlib-credited pages whose Mathlib declarations move ([Say how
   a pull request touches the
   graph](../contributing/working.md#say-how-a-pull-request-touches-the-graph),
   [Mathlib-credited pages](../graph/maintaining.md#mathlib-credited-pages)).

4. **Keep it close to `main`.** Merge `main` in, never rebase, so the first
   commit stays exactly what `pinned_bump.py` produced:

   ```sh
   git fetch origin main
   python3 scripts/bump/bump_branch.py status                 # how far behind, what conflicts
   python3 scripts/bump/bump_branch.py merge-main --adjacent  # merge, resolve, commit
   ```

   `merge-main` resolves the provenance manifest row by row, and `--adjacent`
   also merges a doc-comment rewrite on one side against an edit of the next
   line on the other, as docstring campaigns produce. The rules are in
   `scripts/bump/bump_branch.py`. It only replaces files as `git merge` left
   them, so `git add` each file you edit once it is resolved, and stage the
   affected ledger shards with the Lean files. A bump branch whose
   `scripts/check_formal_math_sync.py` and `scripts/bump/` predate the ledger's
   module files takes `main`'s copies (commit them) before merging a `main`
   that has them. Check a provenance merge you made by hand, fully staged, with
   `python3 scripts/bump/bump_branch.py resolve-manifest --check-only`.

   Other conflicts are yours:

   1. Resolve each conflicted file and `git add` it.
   2. Run `bump_branch.py resolve-manifest`. For each row it lists, record a
      rationale with `python3 scripts/check_formal_math_sync.py
      --record-divergence PATH --rationale TEXT --backport pending`, run
      `git add -A provenance/`, and run `resolve-manifest` again.

   Then re-run any fixer the bump needs, such as a rename script: code from
   `main`, or a conflict resolved in its favour, can bring back old names.
   Build; `bump_branch.py breakage <build log>` lists, for each failing module,
   the `main` pull requests that changed it. Fix, commit, push.

5. **Warm CI early, and keep it warm.** Dispatch `bump-cache.yml` from `main`
   with the pull request number and the head you reviewed:

   ```sh
   gh workflow run bump-cache.yml --repo facebookresearch/atlas-lean --ref main \
     -f pull-request=<number> -f head-sha=<full head SHA>
   ```

   It runs `main`'s bump guard on that head, builds and checks it as CI does,
   and saves the build where the bump's own CI and later dispatches find it. It
   runs on a 64-core runner, at about $0.16 a minute (about $8 for a cold
   build).

   - Dispatch first as soon as the bump's head passes the guard (a cold build,
     about 50 minutes). Leave the branch alone until that run finishes: a run
     that times out saves a checkpoint that only a dispatch for the same head
     can resume.
   - Dispatch again after each merge of `main`.
   - Dispatch last for the head that will land, and land it once that run
     reports `Saved` (or `Already warm`) and the required checks are green.
     Re-run the bump's own CI once a warm-up reports `Saved`: without it, that
     run is a cold build of several hours.

6. **Land it.** Land it right after a merge of `main` whose required checks
   passed, at a quiet hour (11:00 to 13:00 UTC has the fewest landings), through
   the current route ([How PRs merge](merging.md#how-prs-merge)). If GitHub's
   merge queue is in use, queue it at the front with `enqueuePullRequest`
   (`jump: true`, `expectedHeadOid` set to the head you checked), which needs
   the "Jump to the front of the queue" permission; jumping restarts every
   build behind it, so only bumps jump. If `main` conflicts with the bump
   before it lands, go back to step 4.

7. **After it merges,** dispatch Blueprint Pages on `main` once, so that later
   runs find the Mathlib graph saved for the new pins:

   ```sh
   gh workflow run blueprint-pages.yml --repo facebookresearch/atlas-lean --ref main
   ```

   Pull requests that fail on the new toolchain wait until their authors merge
   `main` and fix them. Post the common fixes on the bump pull request so they
   are easy to find.

## Contributors and agents

A bump forces a new build on every machine. While the bump waits to land,
build its head in a separate worktree. Once it has merged, merge `main` into
your branch and copy that build's `.lake` into your worktree
(`cp -a --reflink=auto`), so only what changed gets rebuilt. A pull request
whose CI ran before the bump merged has not been tested on the new toolchain:
merge `main` into it and let CI run before it lands. The
[atlas-merge-queue](../../.agents/skills/atlas-merge-queue/SKILL.md#after-a-lean-or-mathlib-bump)
skill gives the queue's rules after a bump.
