# Merge checks

Off-GitHub checks run on maintainers' machines at the exact commit a
[maintainers' push](merging.md#how-prs-merge) lands on `main`. Together with
merge-group required checks, they are the checks of record; GitHub runner
backlogs do not hold a passing batch.

## Before a pull request joins a batch

Apply the [landing conditions](merging.md#how-prs-merge), including change
requests and merge-area coverage, before admitting the row.

- **One independent exact-head review** by someone whose approval counts
  ([Who may approve](merging.md#who-may-approve);
  [Reviewing](../contributing/reviewing.md)). Later heads need review only of
  what changed and what depends on it.
- **Added-Lean scan** for `sorry`, `admit`, `native_decide`, `+native`,
  `ofReduceBool`, `axiom`, `implemented_by`, `extern`, `unsafe` and
  `skipKernelTC`.
- **Protected paths:** CI, build, agent-guidance and security changes also need
  an approval accepted for those paths.

PRs changing only comments, links, placements or credits get scripted checks
and a light read; full review is kept for risky kinds (famous problems, build
and agent files, outside authors).

## On the batch, at its exact tip

- **Build and axiom audit:** clean full build of libraries and tests; only
  `propext`, `Classical.choice` and `Quot.sound`, with no `sorry` or escape
  hatches.
- **`scripts/check.sh preflight`** (also lists added quoted passages via
  `scripts/checks/check_quoted_passages.py` without failing).
- **Graph checks:** pages match generator, link rows name existing
  declarations, placements and taxonomy hold, and held-page rules
  ([How PRs merge](merging.md#how-prs-merge)) hold.
- **Security read:** inspect the exact commit for secrets, private references
  and anything touching the checks.
- **Last look:** re-read every PR's head and reviews from GitHub right before
  pushing; if `main` moved, replay rows on the new `main` and re-check.

## After the push

GitHub CI checks `main` again ([What it is for](github-ci.md#what-it-is-for)),
and maintainers audit a sample of landed rows (every risky row).
