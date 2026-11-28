# NUMBERLINK with obstacles (vertex-disjoint paths in grid graphs) is NP-complete

The decision problem [NUMBERLINK with obstacles (vertex-disjoint paths in grid graphs)](numberlink-with-obstacles-dec.md) belongs to NP, and every decision problem in NP reduces to it by a polynomial-time many-one reduction.

Here NP-complete means: in NP and NP-hard, that is, every decision problem in NP reduces to it by a polynomial-time many-one reduction.

The proof has two independent parts: [NUMBERLINK with obstacles (vertex-disjoint paths in grid graphs) belongs to NP](numberlink-with-obstacles-mem-np.md), and [SAT reduces to NUMBERLINK with obstacles (vertex-disjoint paths in grid graphs)](sat-dec-poly-many-one-red-numberlink-wit.md), a reduction in the direction from SAT to this problem. Since SAT is NP-complete and NP-hardness transfers along polynomial-time many-one reductions, the reduction gives NP-hardness.

## Depends on

- [Numberlink With Obstacles Dec](numberlink-with-obstacles-dec.md)
- [NP-complete decision problems](../../../complexity-classes/mahaney-s-theorem/npcomplete.md)

## Proof depends on

- [NUMBERLINK with obstacles (vertex-disjoint paths in grid graphs) belongs to NP](numberlink-with-obstacles-mem-np.md)
- [SAT reduces to NUMBERLINK with obstacles (vertex-disjoint paths in grid graphs)](sat-dec-poly-many-one-red-numberlink-wit.md)
- [Cook–Levin theorem](../../cook-levin/polynomial-time-verifier-for-sat/part-08/cook-levin-sat-np-complete.md)
- [NP-hardness transfers along reductions](../../satisfiability/3-satisfiability/np-hard-of-poly-many-one-red.md)

## Sources

- Lynch (1975); Adcock et al. (2015).
