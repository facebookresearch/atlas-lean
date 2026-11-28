# GROUPING BY SWAPPING is NP-complete

The decision problem [GROUPING BY SWAPPING](grouping-by-swapping-dec.md) belongs to NP, and every decision problem in NP reduces to it by a polynomial-time many-one reduction.

Here NP-complete means: in NP and NP-hard, that is, every decision problem in NP reduces to it by a polynomial-time many-one reduction.

The proof has two independent parts: [GROUPING BY SWAPPING belongs to NP](grouping-by-swapping-mem-np.md), and [SAT reduces to GROUPING BY SWAPPING](sat-dec-poly-many-one-red-grouping-by-sw.md), a reduction in the direction from SAT to this problem. Since SAT is NP-complete and NP-hardness transfers along polynomial-time many-one reductions, the reduction gives NP-hardness.

## Depends on

- [Grouping By Swapping Dec](grouping-by-swapping-dec.md)
- [NP-complete decision problems](../../../complexity-classes/mahaney-s-theorem/npcomplete.md)

## Proof depends on

- [GROUPING BY SWAPPING belongs to NP](grouping-by-swapping-mem-np.md)
- [SAT reduces to GROUPING BY SWAPPING](sat-dec-poly-many-one-red-grouping-by-sw.md)
- [Cook–Levin theorem](../../cook-levin/polynomial-time-verifier-for-sat/part-08/cook-levin-sat-np-complete.md)
- [NP-hardness transfers along reductions](../../satisfiability/3-satisfiability/np-hard-of-poly-many-one-red.md)

## Sources

- Garey and Johnson (1979), [SR21]; Howell (1977, unpublished).
