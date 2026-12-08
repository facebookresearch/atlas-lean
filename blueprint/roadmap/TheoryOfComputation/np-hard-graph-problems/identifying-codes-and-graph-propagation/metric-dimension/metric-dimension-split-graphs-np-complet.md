# METRIC DIMENSION for split graphs is NP-complete

The decision problem METRIC DIMENSION for split graphs is NP-complete: it belongs to NP, and
every decision problem in NP has a polynomial-time many-one reduction to it.

Source: Garey and Johnson (1979), [GT61]; Epstein, Levin and Woeginger (2015).

Here NP-complete means: in NP and NP-hard, that is, every decision problem in NP reduces to it by a polynomial-time many-one reduction.

The proof has two independent parts: [METRIC DIMENSION for split graphs belongs to NP](metric-dimension-split-graphs-mem-np.md), and [SAT reduces to METRIC DIMENSION for split graphs](sat-dec-poly-many-one-red-metric-dimensi-2.md), a reduction in the direction from SAT to this problem. Since SAT is NP-complete and NP-hardness transfers along polynomial-time many-one reductions, the reduction gives NP-hardness.

## Depends on

- [The decision problem METRIC DIMENSION for split graphs](metric-dimension-split-graphs-dec.md)
- [NP-complete decision problems](../../../structural-complexity/time-and-space-classes/mahaney-s-theorem/npcomplete.md)

## Proof depends on

- [METRIC DIMENSION for split graphs belongs to NP](metric-dimension-split-graphs-mem-np.md)
- [SAT reduces to METRIC DIMENSION for split graphs](sat-dec-poly-many-one-red-metric-dimensi-2.md)
- [Cook–Levin theorem](../../../structural-complexity/cook-levin-and-np-theory/polynomial-time-verifier-for-sat/part-08/cook-levin-sat-np-complete.md)
- [NP-hardness transfers along reductions](../../../np-hard-problems-beyond-graphs/k-sat-and-monotone-satisfiability/3-satisfiability/np-hard-of-poly-many-one-red.md)
