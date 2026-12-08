# MAXIMUM CUT ON CIRCLE GRAPHS is NP-complete

The decision problem MAXIMUM CUT ON CIRCLE GRAPHS belongs to NP, and every decision problem in NP has a polynomial-time many-one reduction to it.

Here NP-complete means: in NP and NP-hard, that is, every decision problem in NP reduces to it by a polynomial-time many-one reduction.

The proof has two independent parts: [SIMPLE MAX CUT for circle graphs belongs to NP](part-01/simple-max-cut-circle-graphs-mem-np.md), and [SAT reduces to SIMPLE MAX CUT for circle graphs](part-01/sat-dec-poly-many-one-red-simple-max-cut-2.md), a reduction in the direction from SAT to this problem. Since SAT is NP-complete and NP-hardness transfers along polynomial-time many-one reductions, the reduction gives NP-hardness.

## Depends on

- [MAXIMUM CUT ON CIRCLE GRAPHS as a decision problem](simple-max-cut-circle-graphs-dec.md)
- [NP-complete decision problems](../../../structural-complexity/time-and-space-classes/mahaney-s-theorem/npcomplete.md)

## Proof depends on

- [SIMPLE MAX CUT for circle graphs belongs to NP](part-01/simple-max-cut-circle-graphs-mem-np.md)
- [SAT reduces to SIMPLE MAX CUT for circle graphs](part-01/sat-dec-poly-many-one-red-simple-max-cut-2.md)
- [Cook–Levin theorem](../../../structural-complexity/cook-levin-and-np-theory/polynomial-time-verifier-for-sat/part-08/cook-levin-sat-np-complete.md)
- [NP-hardness transfers along reductions](../../../np-hard-problems-beyond-graphs/k-sat-and-monotone-satisfiability/3-satisfiability/np-hard-of-poly-many-one-red.md)

## Sources

- M. R. Garey and D. S. Johnson, *Computers and Intractability: A Guide to the Theory of NP-Completeness*, W. H. Freeman (1979), problem [ND16] MAX CUT (comment: SIMPLE MAX CUT, all weights 1).
- D. S. Johnson, "The NP-completeness column: an ongoing guide", Journal of Algorithms 6 (1985), 434-451, doi:10.1016/0196-6774(85)90012-4, Table 1.
- C. M. H. de Figueiredo, A. A. de Melo, D. Sasaki and A. Silva, "Revising Johnson's table for the 21st century", Discrete Applied Mathematics 323 (2022), 184-200, doi:10.1016/j.dam.2021.05.021, Table 1.
- C. Buchheim and L. Zheng, "Fixed linear crossing minimization by reduction to the maximum cut problem", COCOON 2006, Lecture Notes in Computer Science 4112, 507-516, doi:10.1007/11809678_53.
- S. Masuda, K. Nakajima, T. Kashiwabara and T. Fujisawa, "Crossing minimization in linear embeddings of graphs", IEEE Transactions on Computers 39 (1990), 124-127, doi:10.1109/12.46286.
