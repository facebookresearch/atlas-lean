# GRAPH SQUARE ROOT is NP-complete

The decision problem GRAPH SQUARE ROOT belongs to NP, and every decision problem in NP has a polynomial-time many-one reduction to it.

Here NP-complete means: in NP and NP-hard, that is, every decision problem in NP reduces to it by a polynomial-time many-one reduction.

The proof has two independent parts: [GRAPH SQUARE ROOT belongs to NP](graph-square-root-mem-np.md), and [SAT reduces to GRAPH SQUARE ROOT](sat-dec-poly-many-one-red-graph-square-r.md), a reduction in the direction from SAT to this problem. Since SAT is NP-complete and NP-hardness transfers along polynomial-time many-one reductions, the reduction gives NP-hardness.

## Depends on

- [GRAPH SQUARE ROOT as a decision problem](graph-square-root-dec.md)
- [NP-complete decision problems](../../../structural-complexity/time-and-space-classes/mahaney-s-theorem/npcomplete.md)

## Proof depends on

- [GRAPH SQUARE ROOT belongs to NP](graph-square-root-mem-np.md)
- [SAT reduces to GRAPH SQUARE ROOT](sat-dec-poly-many-one-red-graph-square-r.md)
- [Cook–Levin theorem](../../../structural-complexity/cook-levin-and-np-theory/polynomial-time-verifier-for-sat/part-08/cook-levin-sat-np-complete.md)
- [NP-hardness transfers along reductions](../../../np-hard-problems-beyond-graphs/k-sat-and-monotone-satisfiability/3-satisfiability/np-hard-of-poly-many-one-red.md)

## Sources

- R. Motwani and M. Sudan, "Computing roots of graphs is hard", Discrete Applied Mathematics 54 (1994), 81-88, doi:10.1016/0166-218X(94)00023-9.
- recorded in B. Farzad and M. Karimi, "Square-root finding problem in graphs, a complete dichotomy theorem", arXiv:1210.7684 (2012), Section 1.
