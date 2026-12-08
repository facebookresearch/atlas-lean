# MAXIMUM CUT ON PERFECT GRAPHS is NP-complete

The decision problem MAXIMUM CUT ON PERFECT GRAPHS belongs to NP, and every decision problem in NP has a polynomial-time many-one reduction to it.

Here NP-complete means: in NP and NP-hard, that is, every decision problem in NP reduces to it by a polynomial-time many-one reduction.

The proof has two independent parts: [SIMPLE MAX CUT for perfect graphs belongs to NP](simple-max-cut-perfect-mem-np.md), and [SAT reduces to SIMPLE MAX CUT for perfect graphs](sat-dec-poly-many-one-red-simple-max-cut-9.md), a reduction in the direction from SAT to this problem. Since SAT is NP-complete and NP-hardness transfers along polynomial-time many-one reductions, the reduction gives NP-hardness.

## Depends on

- [MAXIMUM CUT ON PERFECT GRAPHS as a decision problem](simple-max-cut-perfect-dec.md)
- [NP-complete decision problems](../../../structural-complexity/time-and-space-classes/mahaney-s-theorem/npcomplete.md)

## Proof depends on

- [SIMPLE MAX CUT for perfect graphs belongs to NP](simple-max-cut-perfect-mem-np.md)
- [SAT reduces to SIMPLE MAX CUT for perfect graphs](sat-dec-poly-many-one-red-simple-max-cut-9.md)
- [Cook–Levin theorem](../../../structural-complexity/cook-levin-and-np-theory/polynomial-time-verifier-for-sat/part-08/cook-levin-sat-np-complete.md)
- [NP-hardness transfers along reductions](../../../np-hard-problems-beyond-graphs/k-sat-and-monotone-satisfiability/3-satisfiability/np-hard-of-poly-many-one-red.md)

## Sources

- M. R. Garey and D. S. Johnson, *Computers and Intractability: A Guide to the Theory of NP-Completeness*, W. H. Freeman (1979), problem [ND16] MAX CUT (comment: SIMPLE MAX CUT, all weights 1).
- H. L. Bodlaender and K. Jansen, "On the complexity of the maximum cut problem", Nordic Journal of Computing 7(1) (2000), 14-31 (conference version: STACS 94, Lecture Notes in Computer Science 775 (1994), 769-780, doi:10.1007/3-540-57785-8_189).
- L. Lovász, "Normal hypergraphs and the perfect graph conjecture", Discrete Mathematics 2 (1972), 253-267, doi:10.1016/0012-365X(72)90006-4.
- D. S. Johnson, "The NP-completeness column: an ongoing guide", Journal of Algorithms 6 (1985), 434-451, doi:10.1016/0196-6774(85)90012-4, Table 1.
- C. M. H. de Figueiredo, A. A. de Melo, D. Sasaki and A. Silva, "Revising Johnson's table for the 21st century", Discrete Applied Mathematics 323 (2022), 184-200, doi:10.1016/j.dam.2021.05.021, Table 1.
