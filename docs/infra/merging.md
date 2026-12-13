# Merging pull requests

## How PRs merge

Maintainers merge approved pull requests in batches. Each batch takes every
pull request that is ready when it starts, with no cap, so batches run one
after another, each currently two to three hours from start to push. In the
seven batches pushed on 12 December 2026 before 21:00 UTC, 277 pull requests
landed, from 1 to 99 per batch. Do not push to `main` yourself, and do not
rely on GitHub's merge queue or auto-merge.

A pull request joins a batch when:

- it comes from an onboarded contributor, targets `main` and is not a draft;
- it has a GitHub approval at its exact current head from someone other than
  its author that counts under [Who may approve](#who-may-approve), and whose
  review covers every statement page the pull request touches, other than
  pages held out of its landing;
- each file whose code owner must be a maintainer (workflows, files that the
  required checks read, the Mathlib-moves ledger in `scripts/mathlib-moves.d/`)
  has that code owner's approval;
- no change request stands at its head, from a person or a review agent;
- each
  [held page](../graph/maintaining.md#splits-held-pages-and-withheld-declarations)
  it touches keeps its hold, and changes only with a maintainer's sign-off for
  that page;
- it has not merged before, unless its new approved head descends from the
  head that merged.

[Who may approve](#who-may-approve) says which approval each pull request
needs.

Maintainers resolve a conflict with `main`, or with the pull requests ahead
in the batch, in the pull request's landing merge, and someone other than
whoever resolved it reviews the resolution; a conflict that needs the
author's judgment waits until the author merges `main` into the pull request.
When a review's findings are mechanical, maintainers may add a fix commit on
top of the approved head, reviewed at its own exact head. The GitHub
workflows' results help, but the gate is the checks on the combined batch.

### A batch, step by step

1. **Freeze.** The maintainers' integration agent lists every pull request
   that meets the conditions above, reading heads and reviews from GitHub
   at that moment.
2. **Build.** On a branch from the current `main`, it adds one row per pull
   request: a merge of the approved head, with any fix commit or conflict
   resolution. The maintainers' own reviewed changes to what is already on
   `main` (page and docstring fixes, tool fixes) ride in the batch as rows of
   their own.
3. **Check.** The [checks on the batch](#checks-on-the-batch) run on the
   combined tree.
4. **Drop.** A row that fails a check, or whose pull request gets a new head
   after the freeze, leaves the batch with whatever depends on it; the other
   rows are replayed without it and go on. The batch is rebuilt as a whole
   only when `main` moves under it (its rows are then replayed on the new
   `main`) or when a failure cannot be traced to particular rows. A dropped
   pull request joins the next batch once it meets the conditions again; if
   it needs its author, a review or a comment says what.
5. **Push.** A maintainer's publishing step moves `main` to the batch
   ([The push](#the-push)).

Each row is one commit on `main`'s first-parent history, so
`git log --first-parent main` lists the rows in the order they landed:

| Commit | What landed |
| --- | --- |
| `Merge pull request #N from owner/branch` | the pull request, at its approved head |
| the same, with `Maintainers' fix <sha> carried.` in its message | the approved head with a maintainers' fix commit on top |
| the same, with `Conflicts resolved in this landing merge:` and the files | the approved head, with the conflicts resolved in the merge |
| `Squashes #N at <head>` | rarely, when its history cannot land as it is: the approved head's changes as one commit, its author kept and co-authors credited |
| any other subject | a maintainers' reviewed change to what is on `main` |

### Checks on the batch

Before a batch is pushed, the maintainers' tools check the combined tree:

- a full build of the libraries and their tests, from a clean checkout;
- an axiom audit (only `propext`, `Classical.choice` and `Quot.sound`, and no
  `sorry` or other escape hatch) and a scan for forbidden constructs;
- an import check: no dangling imports, and the libraries' layering kept (for
  example, `MathlibExt` imports neither CSLib nor Physlib);
- the graph and page checks: pages match the generator, link rows name
  existing declarations, the maths renders, placements and the taxonomy hold,
  no page is duplicated, and a held page changes only with a maintainer's
  sign-off and keeps its hold;
- `scripts/test_scripts.sh` and the preflight checks;
- AutoformBot's own lint and tests, when the batch changes `autoform/`;
- that the merge history lists exactly the batch's pull requests, and that
  nothing collides with an open graph-sync batch;
- just before the push, every pull request's head and reviews, read again
  from GitHub, and the code owners' approvals of protected paths.

A finding drops that pull request, and whatever depends on it, from the batch;
it never blocks the rest.

### The push

The rows sit on top of the `main` the batch was built on, and the push is a
fast-forward: `main` moves only if nobody pushed in between. If `main` has
moved, each row is replayed on the new `main` with the same changes, and only
what the new `main` brings is checked again before the push. GitHub then
marks each pull request merged, since its head is in `main`. A squashed pull
request is closed with a note naming the commit that landed it.

While a pull request waits:

- Don't push to it once it is approved, unless you want a new review: a new
  head needs a new approval, and drops the pull request from the batch under
  way.
- Don't rewrite an approved head's history.
- Don't edit its description after it merges
  ([why](../contributing/graph-in-pull-requests.md#the-graph-line)).

A graph-sync batch lands through its own pull request once a code owner has
reviewed it; if `main` has moved by then, it lands as a merge onto the current
`main`, with the checks run again.

## Changes to `.github/`

The batches cannot change workflow files. A pull request that touches
`.github/` outside the issue templates merges on GitHub instead: a code owner
other than its author approves its exact head, the
[required checks](checks.md#required-checks) pass, and a maintainer merges
it. Tell the maintainers first, so that their next batch lands around it; the
batch under way is then replayed on the new `main`.

## Who may approve

Each pull request needs an independent approval at its exact head (for
example, Charles Arnal's agent or the maintainers' review agents) plus the
maintainers' own quality and security gates (the
[checks on the batch](#checks-on-the-batch) and the
[required checks](checks.md#required-checks)), besides every other approval
[CONTRIBUTING.md](../../CONTRIBUTING.md) requires. The approval is posted from
an account attributable to a named person (their own account, or an app or
agent account whose approval names the maintainer who runs it; not a
workflow's or other shared login), by a maintainer, someone with write access,
an agent one of them runs, or a reviewer the maintainers have vetted for it.
An approval counts for the merge queue when it is at the exact head and its
approver is a code owner (CODEOWNERS at the PR's base) of every changed path
that CODEOWNERS covers; for a pull request that changes no covered path, an
approval by someone with write access to the repository counts.

- Its approver authored and committed none of its commits and is on no side
  that did (a person and the agents acting for them count as one side).

A change to this section or its pointers needs the same independent exact-head
approval and gates, and nothing more.

## GitHub's merge queue (not used today)

`main`'s rules still configure GitHub's merge queue, but nothing lands through
it today. It tests each entry on top of `main` and the entries ahead of it, and
lands it only if the required checks pass on that tree. If it is used again,
follow the [atlas-merge-queue](../../.agents/skills/atlas-merge-queue/SKILL.md)
skill.
`.github/workflows/auto-merge.yml` serves it.
