# DOMINATING SET ON CLAW-FREE GRAPHS is NP-complete

The decision problem DOMINATING SET ON CLAW-FREE GRAPHS belongs to NP, and every decision problem in NP has a polynomial-time many-one reduction to it.

Here NP-complete means: in NP and NP-hard, that is, every decision problem in NP reduces to it by a polynomial-time many-one reduction.

The proof has two independent parts: [DOMINATING SET for claw-free graphs belongs to NP](dominating-set-claw-free-mem-np.md), and [SAT reduces to DOMINATING SET for claw-free graphs](sat-dec-poly-many-one-red-dominating-set-5.md), a reduction in the direction from SAT to this problem. Since SAT is NP-complete and NP-hardness transfers along polynomial-time many-one reductions, the reduction gives NP-hardness.

## Depends on

- [DOMINATING SET ON CLAW-FREE GRAPHS as a decision problem](dominating-set-claw-free-dec.md)
- [NP-complete decision problems](../../../structural-complexity/time-and-space-classes/mahaney-s-theorem/npcomplete.md)

## Proof depends on

- [DOMINATING SET for claw-free graphs belongs to NP](dominating-set-claw-free-mem-np.md)
- [SAT reduces to DOMINATING SET for claw-free graphs](sat-dec-poly-many-one-red-dominating-set-5.md)
- [Cook–Levin theorem](../../../structural-complexity/cook-levin-and-np-theory/polynomial-time-verifier-for-sat/part-08/cook-levin-sat-np-complete.md)
- [NP-hardness transfers along reductions](../../../np-hard-problems-beyond-graphs/k-sat-and-monotone-satisfiability/3-satisfiability/np-hard-of-poly-many-one-red.md)

## Sources

- M. R. Garey and D. S. Johnson, *Computers and Intractability: A Guide to the Theory of NP-Completeness*, W. H. Freeman (1979), problem [GT2] DOMINATING SET, comment (EDGE DOMINATING SET "is NP-complete, even for planar or bipartite graphs of maximum degree 3").
- M. Yannakakis and F. Gavril, "Edge dominating sets in graphs", SIAM Journal on Applied Mathematics 38 (1980), 364-372, doi:10.1137/0138030.
- C. M. H. de Figueiredo, A. A. de Melo, D. Sasaki and A. Silva, "Revising Johnson's table for the 21st century", Discrete Applied Mathematics 323 (2022), 184-200, doi:10.1016/j.dam.2021.05.021, Table 1 (DOMINATING SET on CLAW-FREE: N [GJ]).
