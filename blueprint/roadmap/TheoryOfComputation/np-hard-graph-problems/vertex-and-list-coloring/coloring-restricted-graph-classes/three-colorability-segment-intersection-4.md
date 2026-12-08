# 3-COLORABILITY OF SEGMENT INTERSECTION GRAPHS is NP-complete

The decision problem 3-COLORABILITY OF SEGMENT INTERSECTION GRAPHS belongs to NP, and every decision problem in NP has a polynomial-time many-one reduction to it.

Here NP-complete means: in NP and NP-hard, that is, every decision problem in NP reduces to it by a polynomial-time many-one reduction.

The proof has two independent parts: [GRAPH 3-COLORABILITY of segment intersection graphs belongs to NP](three-colorability-segment-intersection-4-2.md), and [SAT reduces to GRAPH 3-COLORABILITY of segment intersection graphs](sat-dec-poly-many-one-red-three-colorabi-7.md), a reduction in the direction from SAT to this problem. Since SAT is NP-complete and NP-hardness transfers along polynomial-time many-one reductions, the reduction gives NP-hardness.

## Depends on

- [3-COLORABILITY OF SEGMENT INTERSECTION GRAPHS as a decision problem](three-colorability-segment-intersection-3.md)
- [NP-complete decision problems](../../../structural-complexity/time-and-space-classes/mahaney-s-theorem/npcomplete.md)

## Proof depends on

- [GRAPH 3-COLORABILITY of segment intersection graphs belongs to NP](three-colorability-segment-intersection-4-2.md)
- [SAT reduces to GRAPH 3-COLORABILITY of segment intersection graphs](sat-dec-poly-many-one-red-three-colorabi-7.md)
- [Cook–Levin theorem](../../../structural-complexity/cook-levin-and-np-theory/polynomial-time-verifier-for-sat/part-08/cook-levin-sat-np-complete.md)
- [NP-hardness transfers along reductions](../../../np-hard-problems-beyond-graphs/k-sat-and-monotone-satisfiability/3-satisfiability/np-hard-of-poly-many-one-red.md)

## Sources

- M. R. Garey and D. S. Johnson, *Computers and Intractability: A Guide to the Theory of NP-Completeness*, W. H. Freeman (1979), problem [GT4] GRAPH K-COLORABILITY, comment: "Also remains NP-complete for K = 3 if G is an intersection graph for straight line segments in the plane [Ehrlich, Even, and Tarjan, 1976]".
- G. Ehrlich, S. Even and R. E. Tarjan, "Intersection graphs of curves in the plane", Journal of Combinatorial Theory, Series B 21(1) (1976), 8-20, doi:10.1016/0095-8956(76)90022-8.
- P. Ossona de Mendez, "3-colorability and contacts of segments", Série du CAMS 171 (1999), 1-2, HAL hal-00008547 (Theorem 1: NP-complete even for contact graphs of segments in 4 directions, from the grid T-shape contact representation of planar graphs of H. de Fraysseix, P. Ossona de Mendez and P. Rosenstiehl, "On triangle contact graphs", Combinatorics, Probability and Computing 3 (1994), 233-246, doi:10.1017/S0963548300001139).
