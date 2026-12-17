# GitHub CI

What GitHub's CI does for ATLAS: the workflows in
[`.github/workflows/`](../../.github/workflows), whose files are the reference.
They run on GitHub, and every contributor sees them on their pull requests.
What lands, and by which route, is in [Merging](merging.md).

## What it is for

1. **Build `main` and keep the build.** Each push to `main` compiles every
   library and saves the result in the Actions cache, so the next runs start
   from it. Only workflows can read that cache; contributors build locally
   ([Building a checkout](../using-atlas-lean.md#building-a-checkout)).
2. **Publish.** The work data that agents pick from
   ([Picking work](../contributing/picking-work.md)), and, by hand, the website.
3. **Keep private references out.** The leak check scans what a pull request
   would publish for internal links, ticket numbers, machine names and the like.
4. **Guard the toolchain and the CLA.** On every pull request: pins move only
   together to a shared final release, and the author has signed the CLA.
5. **Check `main` after it moves.** Proofs build, the graph agrees with the
   Lean, the scripts' tests pass. A red result is fixed or reverted by a new
   commit.
6. **Propose toolchain bumps,** weekly.
7. **Check what the merge queue lands.** Maintainers with write access queue
   approved pull requests under a merge task
   ([GitHub's merge queue](merging.md#githubs-merge-queue)); every merge group
   runs every required check first.

## Required checks

GitHub's rules for `main` require these five contexts on every pull request
and every merge group (the maintainers' pushes bypass them):

- `repository integrity`
- `build`
- `check the graph`
- `source-diagnostics`
- `guard`

| Check | Workflow | What it checks | Cost |
| --- | --- | --- | --- |
| repository integrity | `ci.yml` | `scripts/check.sh preflight`: the repository's layout, the scripts' tests, Lean copyright headers and the OpenConjectures source records; AutoformBot's lint and tests when `autoform/` changes | minutes, no Lean |
| build | `ci.yml` | compiles every library, matches OpenConjectures records to the compiled propositions; no `sorry` or `native_decide`; only the three standard axioms; all modules load together | hours from scratch, much less from the cache |
| check the graph | `ci.yml` | `autoform check`: pages and links agree with the Lean; the card move ledger | minutes, no Lean build |
| source-diagnostics | `source-diagnostics.yml` | reports definitions that share a short name across files and the statements marked as wanted; fails only on its own errors | minutes |
| guard | `bump-guard.yml` | the toolchain pins ([Version bumps](version-bumps.md)) and the CLA | minutes; runs again on every label change of an open pull request |

Every merge group also requires `Public references`, the leak check: a failed
or cancelled run of it there drops the group, so there it is no advisory check.

## When each workflow runs

| Workflow | Pull request | Push to `main` | Merge group | Schedule or by hand |
| --- | --- | --- | --- | --- |
| `ci.yml` | skipped | yes, everything, on the 16-core runner | yes | by hand |
| `source-diagnostics.yml` | skipped | yes | yes | by hand |
| `bump-guard.yml` | yes, and on label changes; nothing once closed | no | yes | no |
| `public-references.yml` (leak check: advisory on pull requests, required in merge groups) | on a new head or a title or body edit; nothing once closed | no | yes | no |
| `actionlint.yml` (workflow lint, advisory) | when `.github/` changes | no | no | by hand |
| `website.yml` | no | no | no | by hand: publishes `web/` from a data bundle |
| `bump-pinned-release.yml` | no | no | no | weekly: opens a bump pull request once every pinned library has tagged one final release |
| `bump-cache.yml` | no | no | no | by hand: compiles a bump ahead of time, on a 64-core runner |
| Dependabot | — | — | — | monthly: updates the pinned actions |

So a pull request runs only `guard`, the leak check and, when it changes
`.github/`, the workflow lint. The four other required checks report as
skipped there: on a pull request they neither pass nor fail, and they run on
every push to `main` and in every merge group, which decides what lands. A pull request from a fork
may need a maintainer to approve its first run.

## Cost rules

- No Lean build on pull requests: `main` builds once per push and saves the
  build for the next runs.
- Every job has a timeout. A newer push cancels a pull request's running
  checks; on `main` it only replaces a run still waiting to start.
- The scripts' tests stay fast; slow suites run only when their code changes.
- Labels written with a workflow's own token trigger no other workflow.

## Safety

- Required workflows run on every pull request and merge group, with no branch
  or path filters, from `pull_request`, never `pull_request_target`, and each
  required check comes from exactly one job;
  `scripts/landing/test_merge_queue_checks.py` checks this.
- The leak check runs from `pull_request_target` with read permissions only,
  and its scanner comes from the base branch, never from the pull request.
- A workflow that publishes (the website, a bump pull request) does it in a
  step that runs none of the code it builds; most workflows can only read the
  repository.
- Every outside action is pinned to one exact commit; the workflow lint checks
  it.

## Changes landing

Delete each line once its change is on `main`.

- **Removed workflows:** `graph-sync.yml`, `build-cache.yml` (it saved builds
  from merge groups, which no longer run) and `auto-merge.yml` (it served the
  unused merge queue).
- **Work data:** a new `work-data.yml` publishes the job list after each push
  to `main` whose build passes, and the in-progress list every 15 minutes
  ([Work in progress](work-in-progress.md)).
