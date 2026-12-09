# Checks

What a pull request must pass before it lands, what each check looks at, and
where the checks run today.

## Required checks

Every pull request head must pass these five checks:

- `repository integrity`: quick tests of the repository's layout, of its
  scripts and tools, and of the copyright header of every Lean file. It takes
  about five minutes.
- `build`: compiles every Lean library, which is how Lean checks every proof.
  It then checks that no proof leaves a `sorry` or uses `native_decide`, that
  every result rests only on the three axioms Lean and Mathlib accept, and that
  all modules load together. It starts from a saved build of `main` when it
  can, and recompiles only what differs.
- `check the graph`: `autoform check` on the graph as committed, which checks
  that pages and links agree with the Lean, and the integrity of the card move
  ledger ([Move ledger](../cards.md#move-ledger)). It compiles nothing.
- `source-diagnostics`: lists the definitions that share a short name across
  files, which may be duplicates, and the statements marked as wanted. The
  lists are for information: it fails only when its own tests fail or when it
  cannot read the code.
- `guard`: checks the Lean and Mathlib pins. A change to them must move Lean,
  Mathlib, CSLib and Physlib together to one final release they share
  ([version bumps](../version-bumps.md)). It also checks that the author has
  signed the CLA.

## Advisory checks

These report but never block:

- `public-references` looks for private references, such as ticket numbers,
  internal links or machine names, in everything a pull request would publish
  ([Public references](../contributing/public-references.md)). It stays
  advisory until the maintainers make it required.
- `graph sync` reports what a change leaves out of date in the graph: a link
  to a declaration that no longer exists, a page whose declaration changed, or
  the pages a graph pull request should have written
  ([Maintaining articles](../BLUEPRINT.md#maintaining-articles)).
- The website build builds the site on a pull request that can affect it, and
  never publishes from one
  ([GitHub Actions and publication](../BLUEPRINT.md#github-actions-and-publication)).
- A lint of the workflow files runs on pull requests that change `.github/`.

## What a pull request skips

A check skips what a pull request cannot affect, and a skipped required check
counts as passed:

- `build` is skipped when every changed path is graph data (`blueprint/`,
  `scripts/taxonomy.json`, `scripts/wiki-sync.json`, `scripts/card-moves.jsonl`,
  `scripts/card-moves.d/`, `scripts/mathgraph-map.jsonl`) or documentation
  (Markdown outside `scripts/` and `.github/`, and `.agents/` and `.claude/`).
  `scripts/ci_scope.py` decides.
- `repository integrity` skips the tool test suites of `scripts/test_scripts.sh`
  when every changed path is graph data, documentation, or a Lean file of the
  libraries or under `provenance/` (`ATLAS_TOOL_TESTS`).
- Pushes to `main` run every check and every test.

Resolve a merge conflict before you expect a pull request's checks. A pull
request from a fork may need a maintainer to approve its first run.

## Where the checks run

Today the checks run as GitHub Actions workflows in
[`.github/workflows/`](../../.github/workflows); the files are the reference.

| Check or job | Workflow |
| --- | --- |
| `repository integrity`, `build`, `check the graph` | `ci.yml` |
| `source-diagnostics` | `source-diagnostics.yml` |
| `guard` | `bump-guard.yml` |
| `public-references` | `public-references.yml` |
| `graph sync` | `graph-sync.yml` |
| The website: built on pull requests, published from `main` every six hours | `blueprint-pages.yml` |
| Workflow lint | `actionlint.yml` |
| Save `main`'s build for later pull requests | `build-cache.yml` |
| Open a pull request for a new Lean release, every Monday | `bump-pinned-release.yml` |
| Compile a bump ahead of time, by hand | `bump-cache.yml` |
| Publish AutoformBot's search index, by hand | `autoform-index.yml` |

`codex.yml`, `auto-merge.yml` and `merge-queue-retry.yml` serve Codex review,
which is retired, and GitHub's merge queue, which is not used today.

The required workflows run on every pull request and merge group, without
branch or path filters, and on `pull_request`, never `pull_request_target`.
`scripts/test_merge_queue_checks.py`, which `scripts/check.sh preflight` runs,
checks this, and that each required check comes from exactly one job.

## Safety

- Most workflows can only read the repository. A workflow that publishes (the
  website, the search index, a bump pull request) does it in a step that runs
  none of the code it builds.
- Every outside action is pinned to one exact version; the workflow lint
  checks it.
- A code owner approves every change to `.github/` and to the scripts the
  required checks run ([`.github/CODEOWNERS`](../../.github/CODEOWNERS)).
