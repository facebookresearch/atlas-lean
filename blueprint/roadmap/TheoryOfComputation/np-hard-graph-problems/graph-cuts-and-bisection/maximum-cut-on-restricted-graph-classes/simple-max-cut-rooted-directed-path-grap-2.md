# MAXIMUM CUT ON ROOTED DIRECTED PATH GRAPHS is NP-complete

The decision problem MAXIMUM CUT ON ROOTED DIRECTED PATH GRAPHS belongs to NP, and every decision problem in NP has a polynomial-time many-one reduction to it.

Here NP-complete means: in NP and NP-hard, that is, every decision problem in NP reduces to it by a polynomial-time many-one reduction.

The proof has two independent parts: [SIMPLE MAX CUT for rooted directed path graphs belongs to NP](simple-max-cut-rooted-directed-path-grap-2-2.md), and [SAT reduces to SIMPLE MAX CUT for rooted directed path graphs](sat-dec-poly-many-one-red-simple-max-cut-10.md), a reduction in the direction from SAT to this problem. Since SAT is NP-complete and NP-hardness transfers along polynomial-time many-one reductions, the reduction gives NP-hardness.

## Depends on

- [MAXIMUM CUT ON ROOTED DIRECTED PATH GRAPHS as a decision problem](simple-max-cut-rooted-directed-path-grap.md)
- [NP-complete decision problems](../../../structural-complexity/time-and-space-classes/mahaney-s-theorem/npcomplete.md)

## Proof depends on

- [SIMPLE MAX CUT for rooted directed path graphs belongs to NP](simple-max-cut-rooted-directed-path-grap-2-2.md)
- [SAT reduces to SIMPLE MAX CUT for rooted directed path graphs](sat-dec-poly-many-one-red-simple-max-cut-10.md)
- [Cook–Levin theorem](../../../structural-complexity/cook-levin-and-np-theory/polynomial-time-verifier-for-sat/part-08/cook-levin-sat-np-complete.md)
- [NP-hardness transfers along reductions](../../../np-hard-problems-beyond-graphs/k-sat-and-monotone-satisfiability/3-satisfiability/np-hard-of-poly-many-one-red.md)

## Sources

- D. S. Johnson, "The NP-completeness column: an ongoing guide", Journal of Algorithms 6 (1985), 434-451, doi:10.1016/0196-6774(85)90012-4, Table 1 (SIMPLE MAX CUT for directed path graphs, open there).
- C. M. H. de Figueiredo, A. A. de Melo, D. Sasaki and A. Silva, "Revising Johnson's table for the 21st century", Discrete Applied Mathematics 323 (2022), 184-200, doi:10.1016/j.dam.2021.05.021, Table 1 (entry N [1]).
- R. Adhikary, K. Bose, S. Mukherjee and B. Roy, "Complexity of maximum cut on interval graphs", Discrete & Computational Geometry 70 (2023), 307-322, doi:10.1007/s00454-022-00472-y, Theorem 1.
- F. Gavril, "A recognition algorithm for the intersection graphs of directed paths in directed trees", Discrete Mathematics 13 (1975), 237-249, doi:10.1016/0012-365X(75)90021-7.
