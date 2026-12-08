# GRAPH K-COLORABILITY ON GRAPHS OF BOXICITY AT MOST 2 is NP-complete

The decision problem GRAPH K-COLORABILITY ON GRAPHS OF BOXICITY AT MOST 2 belongs to NP, and every decision problem in NP has a polynomial-time many-one reduction to it.

Here NP-complete means: in NP and NP-hard, that is, every decision problem in NP reduces to it by a polynomial-time many-one reduction.

The proof has two independent parts: [GRAPH K-COLORABILITY ON GRAPHS OF BOXICITY AT MOST 2 belongs to NP](graph-coloring-boxicity-two-mem-np.md), and [SAT reduces to GRAPH K-COLORABILITY ON GRAPHS OF BOXICITY AT MOST 2](sat-dec-poly-many-one-red-graph-coloring-2.md), a reduction in the direction from SAT to this problem. Since SAT is NP-complete and NP-hardness transfers along polynomial-time many-one reductions, the reduction gives NP-hardness.

## Depends on

- [GRAPH K-COLORABILITY ON GRAPHS OF BOXICITY AT MOST 2 as a decision problem](graph-coloring-boxicity-two-dec.md)
- [NP-complete decision problems](../../../structural-complexity/time-and-space-classes/mahaney-s-theorem/npcomplete.md)

## Proof depends on

- [GRAPH K-COLORABILITY ON GRAPHS OF BOXICITY AT MOST 2 belongs to NP](graph-coloring-boxicity-two-mem-np.md)
- [SAT reduces to GRAPH K-COLORABILITY ON GRAPHS OF BOXICITY AT MOST 2](sat-dec-poly-many-one-red-graph-coloring-2.md)
- [Cook–Levin theorem](../../../structural-complexity/cook-levin-and-np-theory/polynomial-time-verifier-for-sat/part-08/cook-levin-sat-np-complete.md)
- [NP-hardness transfers along reductions](../../../np-hard-problems-beyond-graphs/k-sat-and-monotone-satisfiability/3-satisfiability/np-hard-of-poly-many-one-red.md)

## Sources

- M. R. Garey and D. S. Johnson, *Computers and Intractability: A Guide to the Theory of NP-Completeness*, W. H. Freeman (1979), problem [GT4] GRAPH K-COLORABILITY (CHROMATIC NUMBER), the problem restricted here.
- H. Imai and T. Asano, "Finding the connected components and a maximum clique of an intersection graph of rectangles in the plane", Journal of Algorithms 4 (1983), 310-323, doi:10.1016/0196-6774(83)90012-3 (coloring rectangle intersection graphs is NP-complete).
- D. Catanzaro, S. Chaplick, S. Felsner, B. V. Halldórsson, M. M. Halldórsson, T. Hixon, and J. Stacho, "Max point-tolerance graphs", Discrete Applied Mathematics 216 (2017), 84-97, doi:10.1016/j.dam.2015.08.019, arXiv:1508.03810 (records the result for boxicity-2 graphs).
