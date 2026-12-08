# GRAPH COLORING ON GRAPHS WITHOUT A SUBDIVIDED K_{3,3} is NP-complete

The decision problem GRAPH COLORING ON GRAPHS WITHOUT A SUBDIVIDED $K_{3,3}$ belongs to NP, and every decision problem in NP has a polynomial-time many-one reduction to it.

Here NP-complete means: in NP and NP-hard, that is, every decision problem in NP reduces to it by a polynomial-time many-one reduction.

The proof has two independent parts: [CHROMATIC NUMBER belongs to NP for `K₃,₃`-free graphs](chromatic-number-k33-free-mem-np.md), and [SAT reduces to CHROMATIC NUMBER for `K₃,₃`-free graphs](sat-dec-poly-many-one-red-chromatic-numb.md), a reduction in the direction from SAT to this problem. Since SAT is NP-complete and NP-hardness transfers along polynomial-time many-one reductions, the reduction gives NP-hardness.

## Depends on

- [GRAPH COLORING ON GRAPHS WITHOUT A SUBDIVIDED K_{3,3} as a decision problem](chromatic-number-k33-free-dec.md)
- [NP-complete decision problems](../../../structural-complexity/time-and-space-classes/mahaney-s-theorem/npcomplete.md)

## Proof depends on

- [CHROMATIC NUMBER belongs to NP for `K₃,₃`-free graphs](chromatic-number-k33-free-mem-np.md)
- [SAT reduces to CHROMATIC NUMBER for `K₃,₃`-free graphs](sat-dec-poly-many-one-red-chromatic-numb.md)
- [Cook–Levin theorem](../../../structural-complexity/cook-levin-and-np-theory/polynomial-time-verifier-for-sat/part-08/cook-levin-sat-np-complete.md)
- [NP-hardness transfers along reductions](../../../np-hard-problems-beyond-graphs/k-sat-and-monotone-satisfiability/3-satisfiability/np-hard-of-poly-many-one-red.md)

## Sources

- M. R. Garey and D. S. Johnson, *Computers and Intractability: A Guide to the Theory of NP-Completeness*, W. H. Freeman (1979), problem [GT4] GRAPH K-COLORABILITY (comment: remains NP-complete for $K = 3$ and planar graphs).
- D. S. Johnson, "The NP-completeness column: an ongoing guide" (sixteenth edition), Journal of Algorithms 6(3) (1985), 434-451, doi:10.1016/0196-6774(85)90012-4, Table 1 (row K3,3-free, column chromatic number) and Section 3 (K3,3-free graphs contain no subgraph homeomorphic to $K_{3,3}$ but may contain one homeomorphic to $K_5$).
