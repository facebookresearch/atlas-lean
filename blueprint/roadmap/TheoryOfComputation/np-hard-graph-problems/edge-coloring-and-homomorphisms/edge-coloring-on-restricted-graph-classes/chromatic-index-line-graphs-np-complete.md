# CHROMATIC INDEX ON LINE GRAPHS is NP-complete

The decision problem CHROMATIC INDEX ON LINE GRAPHS belongs to NP, and every decision problem in NP has a polynomial-time many-one reduction to it.

Here NP-complete means: in NP and NP-hard, that is, every decision problem in NP reduces to it by a polynomial-time many-one reduction.

The proof has two independent parts: [CHROMATIC INDEX on line graphs belongs to NP](chromatic-index-line-graphs-mem-np.md), and [SAT reduces to CHROMATIC INDEX on line graphs](sat-dec-poly-many-one-red-chromatic-inde-3.md), a reduction in the direction from SAT to this problem. Since SAT is NP-complete and NP-hardness transfers along polynomial-time many-one reductions, the reduction gives NP-hardness.

## Depends on

- [CHROMATIC INDEX ON LINE GRAPHS as a decision problem](chromatic-index-line-graphs-dec.md)
- [NP-complete decision problems](../../../structural-complexity/time-and-space-classes/mahaney-s-theorem/npcomplete.md)

## Proof depends on

- [CHROMATIC INDEX on line graphs belongs to NP](chromatic-index-line-graphs-mem-np.md)
- [SAT reduces to CHROMATIC INDEX on line graphs](sat-dec-poly-many-one-red-chromatic-inde-3.md)
- [Cook–Levin theorem](../../../structural-complexity/cook-levin-and-np-theory/polynomial-time-verifier-for-sat/part-08/cook-levin-sat-np-complete.md)
- [NP-hardness transfers along reductions](../../../np-hard-problems-beyond-graphs/k-sat-and-monotone-satisfiability/3-satisfiability/np-hard-of-poly-many-one-red.md)

## Sources

- L. Cai and J. A. Ellis, "NP-completeness of edge-colouring some restricted graphs", Discrete Applied Mathematics 30(1) (1991), 15-27, doi:10.1016/0166-218X(91)90010-T.
- C. M. H. de Figueiredo, A. A. de Melo, D. Sasaki and A. Silva, "Revising Johnson's table for the 21st century", Discrete Applied Mathematics 323 (2022), 184-200, doi:10.1016/j.dam.2021.05.021, Table 1 (CHROMATIC INDEX on edge (line) graphs) and Section 3 (deciding whether $\chi'(G) = 3$ is NP-complete even for comparability graphs and for line graphs).
