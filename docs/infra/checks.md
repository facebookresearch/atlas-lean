# Checks

## Required checks

Every pull request head must pass these five checks:

- `repository integrity`: quick tests of the repository's layout, its scripts
  and tools, and the copyright header of every Lean file (about five minutes).
  When a change reaches `autoform/`, it also runs AutoformBot's own lint and
  tests.
- `build`: compiles every Lean library, which checks every proof, then checks
  that no proof leaves a `sorry` or uses `native_decide`, that every result
  rests only on the three axioms Lean and Mathlib accept, and that all modules
  load together. It starts from a saved build of `main` when it can.
- `check the graph`: `autoform check` on the graph as committed (pages and links
  agree with the Lean), and the integrity of the card move ledger
  ([Move ledger](../graph/cards.md#move-ledger)). It compiles nothing.
- `source-diagnostics`: lists definitions that share a short name across files
  and the statements marked as wanted, for information. It fails only when its
  own tests fail or it cannot read the code.
- `guard`: checks the Lean and Mathlib pins: a change must move Lean, Mathlib,
  CSLib and Physlib together to one final release they share
  ([version bumps](version-bumps.md)). It also checks that the author has
  signed the CLA.

## Advisory checks

These report but never block:

- `public-references`: private references, such as ticket numbers, internal
  links or machine names, in anything a pull request would publish
  ([Public references](../contributing/public-references.md)).
- `graph sync`: what a change leaves out of date in the graph
  ([Maintaining the graph](../graph/maintaining.md)).
- The website build, on pull requests that can affect the website; it never
  publishes from one
  ([GitHub Actions and publication](website.md#github-actions-and-publication)).
- A lint of the workflow files, on pull requests that change `.github/`.
- `claim branch`: a pull request that claims one task but does not come from
  its claim branch
  ([Claim the work you start](../contributing/picking-work.md#claim-the-work-you-start)).

## What a pull request skips

A check skips what a pull request cannot affect, and a skipped required check
counts as passed. `scripts/ci_scope.py` decides:

- `build` is skipped when every changed path is graph data (`graph/` and
  the graph's data files under `scripts/`), documentation (Markdown outside
  `scripts/`, `.github/` and `autoform/`, and `.agents/` and `.claude/`) or
  AutoformBot's tree (`autoform/`).
- `repository integrity` skips the tool test suites of `scripts/test_scripts.sh`
  (`ATLAS_TOOL_TESTS`) when every changed path is graph data, documentation,
  `autoform/`, or a Lean file of the libraries, and AutoformBot's tests when no
  changed path is in `autoform/` or is `.github/workflows/ci.yml`.
- Pushes to `main` run every check and every test.

Resolve a merge conflict before you expect a pull request's checks. A pull
request from a fork may need a maintainer to approve its first run.

## Where the checks run

The checks are GitHub Actions workflows in
[`.github/workflows/`](../../.github/workflows); the files are the reference.

| Check or job | Workflow |
| --- | --- |
| `repository integrity`, `build`, `check the graph` | `ci.yml` |
| `source-diagnostics` | `source-diagnostics.yml` |
| `guard` | `bump-guard.yml` |
| `public-references` | `public-references.yml` |
| `claim branch` | `claim-branch.yml` |
| `graph sync` | `graph-sync.yml` |
| The website, built on pull requests and published from `main` | `blueprint-pages.yml` |
| Workflow lint | `actionlint.yml` |
| Save `main`'s build for later pull requests | `build-cache.yml` |
| Open a pull request for a new Lean release, every Monday | `bump-pinned-release.yml` |
| Compile a bump ahead of time, by hand | `bump-cache.yml` |

`auto-merge.yml` serves GitHub's merge queue, which is not used today.

Required workflows run on every pull request and merge group, with no branch
or path filters, on `pull_request`, never `pull_request_target`, and each
required check comes from exactly one job; `scripts/landing/test_merge_queue_checks.py`
checks this.

## Safety

- A workflow that publishes (the website, a bump pull request) does it in a
  step that runs none of the code it builds; most workflows can only read the
  repository.
- Every outside action is pinned to one exact version; the workflow lint
  checks it.
