# GRAPH COLORING ON LINE GRAPHS is NP-complete

The decision problem GRAPH COLORING ON LINE GRAPHS belongs to NP, and every decision problem in NP has a polynomial-time many-one reduction to it.

Here NP-complete means: in NP and NP-hard, that is, every decision problem in NP reduces to it by a polynomial-time many-one reduction.

The proof has two independent parts: [CHROMATIC NUMBER belongs to NP for line graphs](chromatic-number-line-graphs-mem-np.md), and [SAT reduces to CHROMATIC NUMBER for line graphs](sat-dec-poly-many-one-red-chromatic-numb-2.md), a reduction in the direction from SAT to this problem. Since SAT is NP-complete and NP-hardness transfers along polynomial-time many-one reductions, the reduction gives NP-hardness.

## Depends on

- [GRAPH COLORING ON LINE GRAPHS as a decision problem](chromatic-number-line-graphs-dec.md)
- [NP-complete decision problems](../../../structural-complexity/time-and-space-classes/mahaney-s-theorem/npcomplete.md)

## Proof depends on

- [CHROMATIC NUMBER belongs to NP for line graphs](chromatic-number-line-graphs-mem-np.md)
- [SAT reduces to CHROMATIC NUMBER for line graphs](sat-dec-poly-many-one-red-chromatic-numb-2.md)
- [Cook–Levin theorem](../../../structural-complexity/cook-levin-and-np-theory/polynomial-time-verifier-for-sat/part-08/cook-levin-sat-np-complete.md)
- [NP-hardness transfers along reductions](../../../np-hard-problems-beyond-graphs/k-sat-and-monotone-satisfiability/3-satisfiability/np-hard-of-poly-many-one-red.md)

## Sources

- M. R. Garey and D. S. Johnson, *Computers and Intractability: A Guide to the Theory of NP-Completeness*, W. H. Freeman (1979), problem [GT4] GRAPH K-COLORABILITY (CHROMATIC NUMBER, the unrestricted problem).
- I. Holyer, "The NP-completeness of edge-coloring", SIAM Journal on Computing 10(4) (1981), 718-720, doi:10.1137/0210055 (deciding whether a cubic graph has chromatic index 3 is NP-complete).
- D. S. Johnson, "The NP-completeness column: an ongoing guide", Journal of Algorithms 6 (1985), 434-451, doi:10.1016/0196-6774(85)90012-4, Table 1 (row "Edge (or line)", column CHROMATIC NUMBER).
- C. M. H. de Figueiredo, A. A. de Melo, D. Sasaki and A. Silva, "Revising Johnson's table for the 21st century", Discrete Applied Mathematics 323 (2022), 184-200, doi:10.1016/j.dam.2021.05.021, Table 1 (row EDGE (OR LINE), column CHR NUM: "N [OG]").
