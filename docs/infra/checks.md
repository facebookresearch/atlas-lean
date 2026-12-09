# Checks

What a pull request must pass before it lands, and how the automatic checks run.
[CI in plain words](ci.md) explains the workflows behind them.

## Required checks

A PR needs these checks to pass before it can be queued, and again on its merge
group before it merges:

- `repository integrity` (CI): the deterministic repository checks.
- `build` (CI): the Lean build and its policy checks.
- `check the graph` (CI): `autoform check` and the card move ledger's checks.
- `source-diagnostics` (Source diagnostics).
- `guard` (Bump guard): the Lean and Mathlib pin check, and the signed CLA.

[How the checks run](#how-the-checks-run) gives
what each checks, which workflows report them, and the advisory checks.

## How the checks run

`check the graph` runs `autoform check` on the graph as committed, and checks
the card move ledger's integrity as the merge commit or merge group combines
it, against the commit it was made from, with `scripts/card_moves.py check`,
which reads the ledger's files and Git tree-entry metadata (names, modes and
types) for regular roadmap `README.md` files, not page contents, and nothing
else: it fails on rows that break a rule among them, an edited frozen file, an
edited, renamed or deleted merged fragment, or new fragments that interact
([Move ledger](../cards.md#move-ledger)). What needs the rest of the tree is
not required: whether each move ends at a live page of its article is the site
build's ledger step's, and whether every move since the base has its row is
`check the cards`'s.

`guard` is the Lean and Mathlib pin check. On a merge group it checks a pin
change again against the queue's base. It also checks that the author of the
PR, and on a merge group of every PR in it, has signed the CLA: the CLA app's
`CLA Signed` label, or a successful `Meta CLA Check` of that app on the head
merged.

The three workflows that report these five checks are configured for
`pull_request` and `merge_group`, without branch or path filters. If a PR has a merge conflict, resolve it before expecting
its PR checks; a fork PR may also need a maintainer to approve the workflow run.
`scripts/test_merge_queue_checks.py`, run by `scripts/check.sh preflight`,
checks their pull-request and merge-group triggers, filters and concurrency
groups, and that each required check comes from exactly one job, with no
job-level `strategy` and no job-level `if` but the one that skips `build` on
some PRs. CI's `decide which checks to run` job (`scripts/ci_scope.py`) skips
`build` on a PR whose every changed path is graph data (`blueprint/`,
`scripts/taxonomy.json`, `scripts/wiki-sync.json`, `scripts/card-moves.jsonl`,
the move ledger's fragments in `scripts/card-moves.d/`,
`scripts/mathgraph-map.jsonl`) or documentation (Markdown outside `scripts/`
and `.github/`, and `.agents/` and `.claude/`), and a skipped required check
counts as passed. On a PR whose every changed path is graph data, documentation,
a Lean file of the nine libraries or under `provenance/`, `repository integrity`
skips the tool test suites of `scripts/test_scripts.sh`, whose tests read
only scripts, workflows and the pins (`ATLAS_TOOL_TESTS`). Merge groups and
pushes to `main` always run every required check, and all of its tests.

The other checks are advisory. Codex does not run on merge groups, but a formal
Codex change request can cancel the PR's CI run while it is still queued or
running; if `build` is cancelled, CI must pass before the PR can be queued. A
completed build is unaffected. `public-references` is configured to run on PRs
and merge groups, but stays advisory until the workflow governance described
under [Public references](../contributing/public-references.md#before-the-check-is-required) is in place. `graph sync` is
configured to run on every PR and merge group, without filters. It reports a
link or marker the Lean leaves behind, and whether a graph PR's wiki is in step
with its own Lean
([Maintaining articles](../BLUEPRINT.md#maintaining-articles)).
Check workflows and Binary64 conformance are path-filtered on PRs. Blueprint
Pages builds `main` every six hours. On a PR, its first job reads the whole diff and
lets the build run only when the PR changes the wiki (`blueprint/`, but
modules' sidecars), the import map, the card move ledger, the tooling that
builds and checks the site, the toolchain pins, a path where the build writes or
fetches its outputs, Git attributes, or a file named like an Autoform output
marker; PRs that change only Lean library files, `scripts/taxonomy.json`,
`scripts/wiki-sync.json` or modules' sidecars run only its unit tests, in a few
minutes, and PRs that change only Lean library files those tests do not read,
provenance and documentation run neither
([GitHub Actions and publication](../BLUEPRINT.md#github-actions-and-publication)).
With write access, `gh workflow run blueprint-pages.yml --ref <branch>` builds
and checks a branch on demand; only `main` publishes.
