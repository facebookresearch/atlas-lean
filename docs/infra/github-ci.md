# GitHub CI

What GitHub's CI does for ATLAS: the workflows in
[`.github/workflows/`](../../.github/workflows), whose files are the reference.
What lands, and by which route, is in [Merging](merging.md).

## What it is for

CI builds `main` once per push and keeps the build in the Actions cache, which
only workflows read (contributors build locally:
[Building a checkout](../using-atlas-lean.md#building-a-checkout)). It checks
every merge group, and `main` again after each push, where a red result is
fixed or reverted by a new commit. On every PR it guards the pins,
the CLA and private references. It publishes the
[work data](../contributing/picking-work.md) and, by hand, the website, and
proposes toolchain bumps weekly.

## Required checks

GitHub's rules for `main` require these five contexts on every PR
and every merge group (the maintainers' pushes bypass them):

- `repository integrity`
- `build`
- `check the graph`
- `source-diagnostics`
- `guard`

| Check | Workflow | What it checks | Cost |
| --- | --- | --- | --- |
| repository integrity | `ci.yml` | `scripts/check.sh preflight`: the repository's layout, the scripts' tests, Lean copyright headers, every Lean file's imports against the import policy; AutoformBot's lint and tests when `autoform/` changes | minutes, no Lean |
| build | `ci.yml` | compiles every library, so every proof; no `sorry` or `native_decide`; only the three standard axioms; all modules load together | hours from scratch, much less from the cache |
| check the graph | `ci.yml` | `autoform check`: pages and links agree with the Lean; the card move ledger; [the data files](../graph/rules.md#the-data-files), the change since the base and [each merge since it](../graph/rules.md#merges) | minutes, no Lean build |
| source-diagnostics | `source-diagnostics.yml` | reports definitions that share a short name across files and the statements marked as wanted; fails only on its own errors | minutes |
| guard | `bump-guard.yml` | the toolchain pins ([Version bumps](version-bumps.md)) and the CLA | minutes; runs again on every label change of an open PR |

`check the graph` compares a merge group with the group's base commit, a push
to `main` with the commit `main` moved from, and a manual run with its first
parent. A run that gives no such base, as a push that creates the branch, fails
the check rather than check the data files alone. To check each merge since
the base, the job fetches the history in between, without the files' contents,
and then the few files the check reads.

Every merge group also requires `Public references`, the leak check: a failed
or cancelled run of it there drops the group.

GitHub judges each required check by its latest run at the head from the app
the rule names (any app if none is named). A same-named status must also pass;
it can block an app-pinned check but cannot replace that app's run. A failed,
timed-out or startup-failure result fails. Skipped and neutral runs pass; an
older failure at the head blocks until replaced. A missing, cancelled, stale
or action-required run gives no passing result.

## When each workflow runs

| Workflow | PR | Push to `main` | Merge group | Schedule or by hand |
| --- | --- | --- | --- | --- |
| `ci.yml` | skipped | yes, everything, on the 16-core runner | yes | by hand |
| `source-diagnostics.yml` | skipped | yes | yes | by hand |
| `bump-guard.yml` | yes, and on label changes; nothing once closed | no | yes | no |
| `public-references.yml` (leak check: advisory on PRs, required in merge groups) | on a new head or a title or body edit; nothing once closed | no | yes | no |
| `actionlint.yml` (workflow lint, advisory) | when `.github/` changes | no | no | by hand |
| `work-data.yml` | no | yes, once its build passes: publishes the job list | no | every 15 minutes, and by hand: publishes the in-progress list ([Work in progress](work-in-progress.md)) |
| `website.yml` | no | no | no | by hand: publishes `web/` from a data bundle |
| `bump-pinned-release.yml` | no | no | no | weekly: opens a bump PR once every pinned library has tagged one final release |
| `bump-cache.yml` | no | no | no | by hand: compiles a bump ahead of time, on a 64-core runner |
| Dependabot | — | — | — | monthly: updates the pinned actions |

A fork's first run may need a maintainer's approval.

## Cost and safety

- No Lean build runs on PRs. Every job has a timeout. New pushes
  cancel running pull-request checks; on `main` they replace only waiting runs.
  Keep script tests fast; run slow suites only when their code or the graph
  data they read changes.
- Required workflows run on every PR and merge group, with no
  branch or path filters. Use `pull_request`, never `pull_request_target`,
  for PRs, and one job per required check
  (`scripts/landing/test_merge_queue_checks.py`).
- `public-references.yml` uses read-only `pull_request_target` with the base
  branch's scanner.
- Most workflows are read-only. A publishing step runs none of the code the
  workflow builds. Labels written with a workflow's own token trigger no workflow.
- External actions are SHA-pinned (`actionlint.yml`).
