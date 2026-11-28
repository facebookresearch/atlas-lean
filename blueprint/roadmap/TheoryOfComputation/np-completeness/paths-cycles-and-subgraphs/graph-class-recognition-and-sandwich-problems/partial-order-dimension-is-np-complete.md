# PARTIAL ORDER DIMENSION is NP-complete

The decision problem [PARTIAL ORDER DIMENSION](partial-order-dimension-dec.md) belongs to NP, and every decision problem in NP reduces to it by a polynomial-time many-one reduction.

Here NP-complete means: in NP and NP-hard, that is, every decision problem in NP reduces to it by a polynomial-time many-one reduction.

The proof has two independent parts: [PARTIAL ORDER DIMENSION belongs to NP](partial-order-dimension-mem-np.md), and [SAT reduces to PARTIAL ORDER DIMENSION](sat-dec-poly-many-one-red-partial-order-3.md), a reduction in the direction from SAT to this problem. Since SAT is NP-complete and NP-hardness transfers along polynomial-time many-one reductions, the reduction gives NP-hardness.

## Depends on

- [Partial Order Dimension Dec](partial-order-dimension-dec.md)
- [NP-complete decision problems](../../../complexity-classes/mahaney-s-theorem/npcomplete.md)

## Proof depends on

- [PARTIAL ORDER DIMENSION belongs to NP](partial-order-dimension-mem-np.md)
- [SAT reduces to PARTIAL ORDER DIMENSION](sat-dec-poly-many-one-red-partial-order-3.md)
- [Cook–Levin theorem](../../cook-levin/polynomial-time-verifier-for-sat/part-08/cook-levin-sat-np-complete.md)
- [NP-hardness transfers along reductions](../../satisfiability/3-satisfiability/np-hard-of-poly-many-one-red.md)

## Sources

- Garey and Johnson (1979), [OPEN7]; Yannakakis (1982).
