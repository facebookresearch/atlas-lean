# Remaining Atlas development material

Part of [#5408](https://github.com/facebookresearch/atlas-lean/issues/5408).
The Formal Conjectures migration and the CPython listsort migration in
[PR #1315](https://github.com/facebookresearch/atlas-lean/pull/1315) do not
retire every development under `Atlas/`.

## StatisticalMechanics

The sources and [migration ledger](../../Atlas/StatisticalMechanics/MIGRATED.md)
remain at `Atlas/StatisticalMechanics/`. Reconcile each existing mapping with
its canonical root-library API before selecting further dependency-ordered
batches. The mathematical foundations belong in the corresponding `MathlibExt`
subjects, algorithmic material in `CSLibExt`, and physical models/results in
`PhyslibExt`. Preserve the separate physics migration in PR #893 rather than
moving its source or ledger paths in these batches.

The remaining prototypes, examples, conditional interfaces, and reusable results
still need per-file dispositions. Retaining these sources at their existing
paths is an interim state, not a completed archival decision or a claim that
all results are proved root-library APIs.

## CDISProbability

Retired. `Atlas/CDISProbability/` is no longer in the tree. The
[CDIS probability migration record](cdis-probability-migration.md) gives the
destination or disposition of each of its files and declarations and links the
development as archived at revision `58bec24aac8a2424ce558edca81652a2ccb07fd0`.
Its reusable results are in `MathlibExt`, with tests in `MathlibExtTest`. The
[reading guide](../teaching/cdis-probability.md) carries the course's credit and
licence notice and names, for each statement of the course, the declaration that
proves it or the declarations it follows from, or which part is formalized, or
says that it is not formalized.

## Completion boundary

Keep #5408 open until the two remaining directories (`Atlas/StatisticalMechanics/`
and `Atlas/CPythonListsort/`, which PR #1315 moves) have documented destinations
or archival dispositions and `Atlas/` is retired as a development directory.
Approval or completion of the Formal Conjectures or CPython batches alone does not meet
that boundary.
