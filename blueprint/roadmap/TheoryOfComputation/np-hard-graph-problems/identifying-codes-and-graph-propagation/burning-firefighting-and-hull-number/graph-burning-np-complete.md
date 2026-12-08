# GRAPH BURNING is NP-complete

The decision problem GRAPH BURNING belongs to NP, and every decision problem in NP has a polynomial-time many-one reduction to it.

Here NP-complete means: in NP and NP-hard, that is, every decision problem in NP reduces to it by a polynomial-time many-one reduction.

The proof has two independent parts: [GRAPH BURNING belongs to NP](graph-burning-mem-np.md), and [SAT reduces to GRAPH BURNING](sat-dec-poly-many-one-red-graph-burning.md), a reduction in the direction from SAT to this problem. Since SAT is NP-complete and NP-hardness transfers along polynomial-time many-one reductions, the reduction gives NP-hardness.

## Depends on

- [GRAPH BURNING as a decision problem](graph-burning-dec.md)
- [NP-complete decision problems](../../../structural-complexity/time-and-space-classes/mahaney-s-theorem/npcomplete.md)

## Proof depends on

- [GRAPH BURNING belongs to NP](graph-burning-mem-np.md)
- [SAT reduces to GRAPH BURNING](sat-dec-poly-many-one-red-graph-burning.md)
- [Cook–Levin theorem](../../../structural-complexity/cook-levin-and-np-theory/polynomial-time-verifier-for-sat/part-08/cook-levin-sat-np-complete.md)
- [NP-hardness transfers along reductions](../../../np-hard-problems-beyond-graphs/k-sat-and-monotone-satisfiability/3-satisfiability/np-hard-of-poly-many-one-red.md)

## Sources

- S. Bessy, A. Bonato, J. Janssen, D. Rautenbach and E. Roshanbin, "Burning a graph is hard", Discrete Applied Mathematics 232 (2017), 73-87, doi:10.1016/j.dam.2017.07.016.
