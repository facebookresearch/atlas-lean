# GitHub CI

GitHub runs automatic checks (continuous integration, or CI) on each pull request (PR), on each
group of approved PRs its merge queue is about to land (a *merge group*), and on `main`. **A
green PR does not mean that its Lean compiles:** the build is skipped on PRs, so
[build a Lean change locally](../using-atlas-lean.md#building-a-checkout) before handing it in.

If a check failed, [Required checks](#required-checks) says what it tests and its run's log
gives the error. If one is missing, cancelled or waiting for approval, the PR's
[stage](work-in-progress.md#stages) says who acts next. The files in
[`.github/workflows/`](../../.github/workflows) are the reference;
[How PRs merge](merging.md#how-prs-merge) lists what else a PR needs, its approvals included.

## What it is for

CI builds `main` once per push and keeps the build in the Actions cache, which only workflows
read. It checks every merge group, and `main` again after each push, where a red result is
fixed or reverted by a new commit. On every PR it checks the toolchain pins (the fixed versions
of Lean and its libraries) and the Contributor License Agreement (CLA), and scans for private
references. It publishes the [work data](../contributing/picking-work.md) and, by hand, the
website, and proposes toolchain bumps weekly.

## Required checks

GitHub's rules for `main` require these four contexts on every PR
and every merge group (the maintainers' pushes bypass them):

- `repository integrity`
- `build`
- `check the graph`
- `guard`

Of these, only `guard` runs on a PR. The other three report skipped, which GitHub accepts, and
run in the merge group.

| Check | Workflow | What it checks | Cost |
| --- | --- | --- | --- |
| repository integrity | `ci.yml` | `scripts/check.sh preflight`: the repository's layout, the scripts' tests, Lean copyright headers, every Lean file's imports against the import policy; autoform's lint and tests when `autoform/` changes | minutes, no Lean |
| build | `ci.yml` | compiles every library, so every proof; no `sorry` or `native_decide`; only the three standard axioms; all modules load together | hours from scratch, much less from the cache |
| check the graph | `ci.yml` | `autoform check`: pages and links agree with the Lean; the card move ledger; [the data files](../graph/data.md#the-data-files), the change since the base and [each merge since it](../graph/maintaining.md#merges) | minutes, no Lean build |
| guard | `bump-guard.yml` | the toolchain pins ([Version bumps](version-bumps.md)) and the CLA | minutes; runs again on every label change of an open PR |

`check the graph` compares a merge group with the group's base commit, a push
to `main` with the commit `main` moved from, and a manual run with its first
parent. A run that gives no such base, as a push that creates the branch, fails
the check rather than check the data files alone. To check each merge since
the base, the job fetches the history in between, without the files' contents,
and then the few files the check reads.

Every merge group also requires `Public references`, the
[leak check](../contributing/working.md#public-references): a failed or cancelled run of it
there drops the group.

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
| `bump-guard.yml` | yes, and on label changes; nothing once closed | no | yes | no |
| `public-references.yml` (leak check: advisory on PRs, required in merge groups) | on a new head or a title or body edit; nothing once closed | no | yes | no |
| `actionlint.yml` (workflow lint, advisory) | when `.github/` changes | no | no | by hand |
| `work-data.yml` | no | yes, once its build passes: publishes the job list | no | every 15 minutes, and by hand: publishes the in-progress list ([Work in progress](work-in-progress.md)) |
| `close-landed.yml` | no | no | no | every 15 minutes: closes PRs that landed as a new commit, or whose content `main` already had ([The push](merging.md#the-push)) |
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
- The four [required checks](#required-checks) come from workflows that run on every PR and
  merge group, with no branch or path filters. In them, use `pull_request`, never
  `pull_request_target`, for PRs, and one job per required check
  (`scripts/landing/test_merge_queue_checks.py`).
- The separate `public-references.yml` uses read-only `pull_request_target` with the base
  branch's scanner.
- Most workflows are read-only. A publishing step runs none of the code the
  workflow builds. Labels written with a workflow's own token trigger no workflow.
- External actions are SHA-pinned (`actionlint.yml`).
