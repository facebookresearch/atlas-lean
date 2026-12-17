# Merge checks

What the maintainers' internal merge queue checks before it pushes to `main`.
These checks decide what lands. They run off GitHub, on the maintainers'
machines, at the exact commit that will land. GitHub's own workflows run
separately, mostly after the push ([GitHub CI](github-ci.md)). How a pull request
gets into a batch, and whose approval counts, is in
[Merging pull requests](merging.md).

## Before a pull request joins a batch

- **One independent review at its exact head**, by someone whose approval
  counts ([Who may approve](merging.md#who-may-approve)). For Lean, the review
  checks that each statement says what its source says and is not vacuous,
  that the proof is clean, and that nothing duplicates an existing
  declaration. A later head needs only a review of what changed and of what
  depends on it.
- **No change request standing at its head**
  ([How PRs merge](merging.md#how-prs-merge)).
- **A scan of the added Lean** for `sorry`, `admit`, `native_decide`,
  `+native`, `ofReduceBool`, `axiom`, `implemented_by`, `extern`, `unsafe`
  and `skipKernelTC`.
- **Protected paths:** a change to CI, the build, agent guidance or security
  files also needs an approval accepted for those paths.
- **Within the merge task's areas:** every path it changes lies in the areas
  of the merge task the batch lands under
  ([Merge tasks](merging.md#merge-tasks)).

Pull requests that change only comments, links, placements or credits get
scripted checks and a light read; a full review is kept for the risky kinds:
famous problems, build and agent files, and outside authors.

## On the batch, at its exact tip

- **Build and axiom audit:** a full build of the libraries and their tests
  from a clean checkout; every result rests only on `propext`,
  `Classical.choice` and `Quot.sound`, with no `sorry` or other escape hatch.
- **`scripts/check.sh preflight`**, which also lists, without failing, the
  quoted passages the batch adds to the graph's pages and to Lean doc comments
  (`scripts/checks/check_quoted_passages.py`).
- **Graph checks:** pages match their generator, link rows name existing
  declarations, placements and the taxonomy hold, and a held page changes only
  with a maintainer's sign-off and keeps its hold.
- **Security read:** the exact commit is read for secrets, private references
  and anything that touches the checks themselves.
- **Last look:** just before the push, every pull request's head and reviews
  are read again from GitHub. If `main` moved meanwhile, the rows are replayed
  on the new `main`, and what it brings is checked again.

GitHub's checks count where they ran; a backlog of GitHub runners does not
hold a batch whose build passed here.

## When a check fails

The row that fails leaves the batch, with whatever depends on it, and the rest
go on. The pull request joins a later batch once it meets the conditions
again; a comment or a review on it says what is needed.

## After the push

- GitHub CI checks `main` again
  ([When each workflow runs](github-ci.md#when-each-workflow-runs)). A red result
  is fixed, or reverted, by a new commit.
- A sample of the landed rows is audited, every row of a risky kind.
