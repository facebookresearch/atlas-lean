---
name: atlas-pr-stage-labels
description: The stage labels on ATLAS pull requests. Use to read what a pull request's stage label means, to check which label applies, or to restart the labeler.
---

# Label ATLAS pull requests by stage

Every open pull request that is not a draft carries exactly one stage label,
which says whose move it is. The labels are computed and display only: no
gate, review or merge batch reads them, and the next sweep reverts a hand
edit.

## The six labels

These are the only stage labels; their names and descriptions are fixed.

| Label | Description |
| --- | --- |
| `merging` | In the current merge batch: Lean build and axiom audit, then it lands on main. |
| `awaiting-dependency` | Waits for another PR to merge first. |
| `awaiting-author` | Changes requested or a required check failed: the author's move. |
| `needs-maintainer` | Waiting on a step only the maintainers can take before it can merge. |
| `ready-to-merge` | Approved and green: the next merge batch takes it. |
| `awaiting-review` | Waiting for a review verdict on the latest commit. |

## Which label applies

Take the first rule that matches, at the pull request's latest commit:

1. **`merging`:** the pull request is a row of the merge batch that is frozen
   now, from the freeze until main receives the batch. If it drops out of the
   batch, its state decides its label again.
2. **`awaiting-dependency`:** its base branch is not `main`, or the
   maintainers recorded that it merges after another pull request.
3. **`awaiting-author`:** a change request, from a review lane or a person,
   that the same reviewer has not since approved (or the lane superseded in
   its own form) at the latest commit; or a failed required check other than
   `build` (a `build` failure counts only once the merge batch classes it as
   blocking), unless the pull request is held or refused (then
   `needs-maintainer`).
4. **`needs-maintainer`:** the next merge batch skips it for a reason its
   author can't fix: a workflow file to paste, a toolchain pin that needs a
   code owner, a conflict the maintainers resolve with a landing merge or a
   regeneration, a hold, or a CI read refused for an outside author. An
   approved pull request whose only failure is an unclassified `build` check
   is here too. The label never says why.
5. **`ready-to-merge`:** exactly the pull requests the next merge batch would
   take, computed by the same selection the batch uses.
6. **`awaiting-review`:** everything else.

A failed required `build` check alone never sets `awaiting-author`. Once the
merge batch classifies CI failures, a `build` failure classed as blocking sets
`awaiting-author`, and one classed as not completed does not keep a pull
request from `ready-to-merge`.

Drafts carry no stage label; one that has a label loses it. Closed and merged
pull requests keep their last label: nothing writes to them.

The labeler reads metadata only: each open pull request's number, draft flag,
base branch and head; its reviews' state, author and commit; the required
checks' results at the head; and the maintainers' lists of
frozen rows, merge-after orders, holds and refusals. It never reads pull
request text or code, and never parses a review's body.

## Who writes them

A read-only classifier computes the labels. Every write goes through the
publisher route: the GitHub identity that posts the review lanes' verdicts,
with its label command. That command touches these six labels only, never
touches the `CLA Signed` label, and adds or removes a label only when it
changes.

## The write budget

- Review posts come first. Review posts and labels together stay within 400
  writes an hour and 60 a minute. Labels use at most 300 an hour of what
  review posts leave, and pause while review posts are queued.
- Any 403 or 429 response stops label writes for 60 minutes.
- Actionable stages are written first: `merging`, `ready-to-merge`,
  `needs-maintainer`, `awaiting-author` and `awaiting-dependency`. The
  `awaiting-review` backlog follows through the hourly sweeps.

## When labels change

- **A merge batch freezes:** its rows get `merging`, on the batch owner's
  freeze message.
- **Main receives the batch:** `merging` comes off, and rows that dropped out
  of the batch are labelled by their state.
- **A review verdict is posted:** that pull request is labelled again.
- **Every hour:** a sweep labels every other open pull request and reverts
  hand edits. It runs from a session subscription timer in the classifier
  owner's session, never from an Automation.

## Restart the labeler

1. Check that the publisher's label command is the version named in the
   handover, by comparing its checksum.
2. Check that the six labels exist with exactly these names and descriptions.
   Never create another.
3. Check the budget: if a 403 or 429 pause is running, wait for it to end.
4. Run one dry-run sweep and compare it with the last sweep's output. If more
   than 5 % of open non-draft pull requests would change label, stop and ask
   the batch owner.
5. Re-arm the hourly sweep as a session subscription timer in the classifier
   owner's session, never as an Automation.
6. Check that the event triggers still fire: the freeze and the receipt from
   the batch owner, and one pull request's re-evaluation after each review
   verdict.
7. If no sweep has run for more than two hours, the repairs owner restarts it
   and tells the batch owner.
