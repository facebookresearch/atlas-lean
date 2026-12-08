# CHROMATIC INDEX ON PERFECT GRAPHS is NP-complete

The decision problem CHROMATIC INDEX ON PERFECT GRAPHS belongs to NP, and every decision problem in NP has a polynomial-time many-one reduction to it.

Here NP-complete means: in NP and NP-hard, that is, every decision problem in NP reduces to it by a polynomial-time many-one reduction.

The proof has two independent parts: [CHROMATIC INDEX belongs to NP for perfect graphs](chromatic-index-perfect-mem-np.md), and [SAT reduces to CHROMATIC INDEX for perfect graphs](sat-dec-poly-many-one-red-chromatic-inde-4.md), a reduction in the direction from SAT to this problem. Since SAT is NP-complete and NP-hardness transfers along polynomial-time many-one reductions, the reduction gives NP-hardness.

## Depends on

- [CHROMATIC INDEX ON PERFECT GRAPHS as a decision problem](chromatic-index-perfect-dec.md)
- [NP-complete decision problems](../../../structural-complexity/time-and-space-classes/mahaney-s-theorem/npcomplete.md)

## Proof depends on

- [CHROMATIC INDEX belongs to NP for perfect graphs](chromatic-index-perfect-mem-np.md)
- [SAT reduces to CHROMATIC INDEX for perfect graphs](sat-dec-poly-many-one-red-chromatic-inde-4.md)
- [Cook–Levin theorem](../../../structural-complexity/cook-levin-and-np-theory/polynomial-time-verifier-for-sat/part-08/cook-levin-sat-np-complete.md)
- [NP-hardness transfers along reductions](../../../np-hard-problems-beyond-graphs/k-sat-and-monotone-satisfiability/3-satisfiability/np-hard-of-poly-many-one-red.md)

## Sources

- D. S. Johnson, "The NP-completeness column: an ongoing guide", Journal of Algorithms 6(3) (1985), 434-451, doi:10.1016/0196-6774(85)90012-4, Table 1 (row Perfect, column ChrInd, open in 1985).
- L. Cai and J. A. Ellis, "NP-completeness of edge-colouring some restricted graphs", Discrete Applied Mathematics 30(1) (1991), 15-27, doi:10.1016/0166-218X(91)90010-T (NP-complete for regular comparability graphs, which are perfect).
- C. M. H. de Figueiredo, A. A. de Melo, D. Sasaki and A. Silva, "Revising Johnson's table for the 21st century", Discrete Applied Mathematics 323 (2022), 184-200, doi:10.1016/j.dam.2021.05.021.
