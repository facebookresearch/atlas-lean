# PARTIAL ORDER DIMENSION for height-one orders (fixed K >= 4) is NP-complete

For every
fixed `K ≥ 4`, deciding whether a partial order of height one has dimension at most `K` is
NP-complete.

Here NP-complete means: in NP and NP-hard, that is, every decision problem in NP reduces to it by a polynomial-time many-one reduction.

The proof has two independent parts: [PARTIAL ORDER DIMENSION for height-one orders (fixed K >= 4) belongs to NP](partial-order-dimension-height-one-mem-n.md), and [SAT reduces to PARTIAL ORDER DIMENSION for height-one orders (fixed K >= 4)](sat-dec-poly-many-one-red-partial-order-2.md), a reduction in the direction from SAT to this problem. Since SAT is NP-complete and NP-hardness transfers along polynomial-time many-one reductions, the reduction gives NP-hardness.

## Depends on

- [Partial Order Dimension Height One Dec](partial-order-dimension-height-one-dec.md)
- [NP-complete decision problems](../../../complexity-classes/mahaney-s-theorem/npcomplete.md)

## Proof depends on

- [PARTIAL ORDER DIMENSION for height-one orders (fixed K >= 4) belongs to NP](partial-order-dimension-height-one-mem-n.md)
- [SAT reduces to PARTIAL ORDER DIMENSION for height-one orders (fixed K >= 4)](sat-dec-poly-many-one-red-partial-order-2.md)
- [Cook–Levin theorem](../../cook-levin/polynomial-time-verifier-for-sat/part-08/cook-levin-sat-np-complete.md)
- [NP-hardness transfers along reductions](../../satisfiability/3-satisfiability/np-hard-of-poly-many-one-red.md)
