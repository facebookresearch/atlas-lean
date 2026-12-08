# MAXIMUM CUT ON CLAW-FREE GRAPHS is NP-complete

The decision problem MAXIMUM CUT ON CLAW-FREE GRAPHS belongs to NP, and every decision problem in NP has a polynomial-time many-one reduction to it.

Here NP-complete means: in NP and NP-hard, that is, every decision problem in NP reduces to it by a polynomial-time many-one reduction.

The proof has two independent parts: [SIMPLE MAX CUT for claw-free graphs belongs to NP](part-01/simple-max-cut-claw-free-mem-np.md), and [SAT reduces to SIMPLE MAX CUT for claw-free graphs](part-01/sat-dec-poly-many-one-red-simple-max-cut-4.md), a reduction in the direction from SAT to this problem. Since SAT is NP-complete and NP-hardness transfers along polynomial-time many-one reductions, the reduction gives NP-hardness.

## Depends on

- [MAXIMUM CUT ON CLAW-FREE GRAPHS as a decision problem](simple-max-cut-claw-free-dec.md)
- [NP-complete decision problems](../../../structural-complexity/time-and-space-classes/mahaney-s-theorem/npcomplete.md)

## Proof depends on

- [SIMPLE MAX CUT for claw-free graphs belongs to NP](part-01/simple-max-cut-claw-free-mem-np.md)
- [SAT reduces to SIMPLE MAX CUT for claw-free graphs](part-01/sat-dec-poly-many-one-red-simple-max-cut-4.md)
- [Cook–Levin theorem](../../../structural-complexity/cook-levin-and-np-theory/polynomial-time-verifier-for-sat/part-08/cook-levin-sat-np-complete.md)
- [NP-hardness transfers along reductions](../../../np-hard-problems-beyond-graphs/k-sat-and-monotone-satisfiability/3-satisfiability/np-hard-of-poly-many-one-red.md)

## Sources

- H. L. Bodlaender and K. Jansen, "On the complexity of the maximum cut problem", Nordic Journal of Computing 7(1) (2000), 14-31 (conference version: STACS 94, LNCS 775 (1994), 769-780, doi:10.1007/3-540-57785-8_189) (NP-complete for "graphs that are the complement of a bipartite graph", which are claw-free).
- C. M. H. de Figueiredo, A. A. de Melo, D. Sasaki and A. Silva, "Revising Johnson's table for the 21st century", Discrete Applied Mathematics 323 (2022), 184-200, doi:10.1016/j.dam.2021.05.021, Table 1 (MAX CUT on CLAW-FREE: N [20], [20] = Bodlaender and Jansen).
