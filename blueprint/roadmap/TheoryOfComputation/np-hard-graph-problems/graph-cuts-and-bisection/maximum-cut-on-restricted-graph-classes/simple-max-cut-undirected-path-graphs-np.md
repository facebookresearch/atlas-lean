# MAXIMUM CUT ON UNDIRECTED PATH GRAPHS is NP-complete

The decision problem MAXIMUM CUT ON UNDIRECTED PATH GRAPHS belongs to NP, and every decision problem in NP has a polynomial-time many-one reduction to it.

Here NP-complete means: in NP and NP-hard, that is, every decision problem in NP reduces to it by a polynomial-time many-one reduction.

The proof has two independent parts: [SIMPLE MAX CUT for undirected path graphs belongs to NP](simple-max-cut-undirected-path-graphs-me.md), and [SAT reduces to SIMPLE MAX CUT for undirected path graphs](sat-dec-poly-many-one-red-simple-max-cut-16.md), a reduction in the direction from SAT to this problem. Since SAT is NP-complete and NP-hardness transfers along polynomial-time many-one reductions, the reduction gives NP-hardness.

## Depends on

- [MAXIMUM CUT ON UNDIRECTED PATH GRAPHS as a decision problem](simple-max-cut-undirected-path-graphs-de.md)
- [NP-complete decision problems](../../../structural-complexity/time-and-space-classes/mahaney-s-theorem/npcomplete.md)

## Proof depends on

- [SIMPLE MAX CUT for undirected path graphs belongs to NP](simple-max-cut-undirected-path-graphs-me.md)
- [SAT reduces to SIMPLE MAX CUT for undirected path graphs](sat-dec-poly-many-one-red-simple-max-cut-16.md)
- [Cook–Levin theorem](../../../structural-complexity/cook-levin-and-np-theory/polynomial-time-verifier-for-sat/part-08/cook-levin-sat-np-complete.md)
- [NP-hardness transfers along reductions](../../../np-hard-problems-beyond-graphs/k-sat-and-monotone-satisfiability/3-satisfiability/np-hard-of-poly-many-one-red.md)

## Sources

- H. L. Bodlaender and K. Jansen, "On the complexity of the maximum cut problem", Technical Report RUU-CS-91-39, Department of Computer Science, Utrecht University (1991), abstract (SIMPLE MAX CUT "is NP-complete when restricted to one of the following classes: chordal graphs, undirected path graphs, split graphs, tripartite graphs, and graphs that are the complement of a bipartite graph"); conference version STACS 94, LNCS 775 (1994), 769-780, doi:10.1007/3-540-57785-8_189; journal version Nordic Journal of Computing 7(1) (2000), 14-31.
- C. M. H. de Figueiredo, A. A. de Melo, D. Sasaki and A. Silva, "Revising Johnson's table for the 21st century", Discrete Applied Mathematics 323 (2022), 184-200, doi:10.1016/j.dam.2021.05.021, Table 1 (MAX CUT on UNDIRECTED PATH graphs: N [20], [20] = Bodlaender and Jansen).
