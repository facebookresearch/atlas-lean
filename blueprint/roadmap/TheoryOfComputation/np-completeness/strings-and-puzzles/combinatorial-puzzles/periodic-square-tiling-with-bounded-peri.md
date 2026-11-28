# PERIODIC SQUARE-TILING WITH BOUNDED PERIOD is NP-complete

The decision problem [PERIODIC SQUARE-TILING WITH BOUNDED PERIOD](periodic-square-tiling-dec.md) belongs to NP, and every decision problem in NP reduces to it by a polynomial-time many-one reduction.

Here NP-complete means: in NP and NP-hard, that is, every decision problem in NP reduces to it by a polynomial-time many-one reduction.

The proof has two independent parts: [PERIODIC SQUARE-TILING WITH BOUNDED PERIOD belongs to NP](periodic-square-tiling-mem-np.md), and [SAT reduces to PERIODIC SQUARE-TILING WITH BOUNDED PERIOD](sat-dec-poly-many-one-red-periodic-squar.md), a reduction in the direction from SAT to this problem. Since SAT is NP-complete and NP-hardness transfers along polynomial-time many-one reductions, the reduction gives NP-hardness.

## Depends on

- [Periodic Square Tiling Dec](periodic-square-tiling-dec.md)
- [NP-complete decision problems](../../../complexity-classes/mahaney-s-theorem/npcomplete.md)

## Proof depends on

- [PERIODIC SQUARE-TILING WITH BOUNDED PERIOD belongs to NP](periodic-square-tiling-mem-np.md)
- [SAT reduces to PERIODIC SQUARE-TILING WITH BOUNDED PERIOD](sat-dec-poly-many-one-red-periodic-squar.md)
- [Cook–Levin theorem](../../cook-levin/polynomial-time-verifier-for-sat/part-08/cook-levin-sat-np-complete.md)
- [NP-hardness transfers along reductions](../../satisfiability/3-satisfiability/np-hard-of-poly-many-one-red.md)

## Sources

- Garey and Johnson (1979), [GP13], comment (Garey, Johnson, and Papadimitriou, unpublished).
