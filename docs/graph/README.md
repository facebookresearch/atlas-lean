# How the graph works

**The graph maps the results ATLAS wants in Lean: one page per result, linked
to what that result needs.**

You can **state a result** in Lean, **prove a statement** already in Lean, or
**expand a node**, splitting a page too broad to state precisely into smaller ones.
To find and claim one of these tasks, see [Picking work](../contributing/picking-work.md).

## Pages and declarations

Each page states one result in plain mathematical language. Once a Lean
declaration states that result, the page links it; until then the page is
*planned*.

A page keeps apart two kinds of prerequisite. Picture a page for the reverse
triangle inequality: the distances from two points to a third differ by at most
the distance between the two points.

- Writing the result down needs distance, so distance would go under
  `## Depends on`, what the statement needs.
- Proving it also takes the triangle inequality, which the statement never
  mentions, so that would go under `## Proof depends on`, what only the proof
  needs.

```mermaid
flowchart LR
  dist["Distance"] -->|"needed to state it"| rti["Reverse triangle inequality"]
  tri["Triangle inequality"] -->|"needed only to prove it"| rti
```

## When a result becomes a task

Mathematically, distance alone is enough to express the reverse triangle
inequality. ATLAS waits longer before offering the task of stating it in Lean:
the [job list](../contributing/picking-work.md#the-job-list) offers a statement
task only once everything the statement needs is stated and everything the
proof needs is proved
([how readiness is derived](../../autoform/autoform_cli/reference/blueprint-format.md#assertions-and-derived-status)).
So the statement task appears only after the triangle inequality is proved, and
the proof task once the result is stated. Planned prerequisites count as
missing, which is why a planned page lists every one. A page that cannot yet be
stated precisely is a [node still to expand](pages.md#nodes-still-to-expand):
a graph task, never a statement or proof task.

## Which guide do I need?

The graph covers `MathlibExt`, `CSLibExt`, `PhyslibExt`, `Domains` and
`WantedExt`. Its rules are in these guides:

| Job | Read first | Open only when needed |
| --- | --- | --- |
| State or prove a result in Lean | [Stating and proving a result](../contributing/formalising.md), then the target page | [Searching the wiki](pages.md#searching-the-wiki) before adding a helper; [wanted statements](../../library/WantedExt/README.md); [changed declarations](../contributing/working.md#changed-declarations) if affected |
| Write or fix a planned page | [Statement and proof prerequisites](pages.md#statement-and-proof-prerequisites) and [Writing pages](pages.md#writing-pages) | [What settles a claim](../contributing/sources.md#what-settles-a-claim) |
| Expand a node | [Nodes still to expand](pages.md#nodes-still-to-expand), with its expansion steps | The [retirement row](cards.md#move-ledger) and [a new page's row](data.md#the-data-files), not the whole guides |
| Organise pages | [Placing pages and cards](cards.md) | The [move ledger](cards.md#move-ledger) for retired addresses; [the graph's data](data.md) for changed rows |
| Maintain or repair | [Maintaining the graph](maintaining.md), at the operation you need | [The graph's data](data.md) for the files affected; [old branches](maintaining.md#a-pull-request-from-before-the-cutover) only when one needs converting |
