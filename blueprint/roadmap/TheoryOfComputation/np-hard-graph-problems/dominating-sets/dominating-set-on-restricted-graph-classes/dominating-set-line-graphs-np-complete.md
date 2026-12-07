# DOMINATING SET ON LINE GRAPHS is NP-complete

The decision problem DOMINATING SET ON LINE GRAPHS belongs to NP, and every decision problem in NP has a polynomial-time many-one reduction to it.

Here NP-complete means: in NP and NP-hard, that is, every decision problem in NP reduces to it by a polynomial-time many-one reduction.

The proof has two independent parts: [DOMINATING SET belongs to NP for line graphs](dominating-set-line-graphs-mem-np.md), and [SAT reduces to DOMINATING SET for line graphs](sat-dec-poly-many-one-red-dominating-set-11.md), a reduction in the direction from SAT to this problem. Since SAT is NP-complete and NP-hardness transfers along polynomial-time many-one reductions, the reduction gives NP-hardness.

## Depends on

- [DOMINATING SET ON LINE GRAPHS as a decision problem](dominating-set-line-graphs-dec.md)
- [NP-complete decision problems](../../../structural-complexity/time-and-space-classes/mahaney-s-theorem/npcomplete.md)

## Proof depends on

- [DOMINATING SET belongs to NP for line graphs](dominating-set-line-graphs-mem-np.md)
- [SAT reduces to DOMINATING SET for line graphs](sat-dec-poly-many-one-red-dominating-set-11.md)
- [Cook–Levin theorem](../../../structural-complexity/cook-levin-and-np-theory/polynomial-time-verifier-for-sat/part-08/cook-levin-sat-np-complete.md)
- [NP-hardness transfers along reductions](../../../np-hard-problems-beyond-graphs/k-sat-and-monotone-satisfiability/3-satisfiability/np-hard-of-poly-many-one-red.md)

## Sources

- M. R. Garey and D. S. Johnson, *Computers and Intractability: A Guide to the Theory of NP-Completeness*, W. H. Freeman (1979), problem [GT2] DOMINATING SET (comment: the related EDGE DOMINATING SET problem "is NP-complete, even for planar or bipartite graphs of maximum degree 3" [Yannakakis and Gavril]); D. S. Johnson, "The NP-completeness column: an ongoing guide" (sixteenth edition), Journal of Algorithms 6 (1985), 434-451, doi:10.1016/0196-6774(85)90012-4, Table 1 (row "Edge (or Line)", column "DomSet": "N [GJ]"); M. Yannakakis and F. Gavril, "Edge dominating sets in graphs", SIAM Journal on Applied Mathematics 38 (1980), 364-372, doi:10.1137/0138030.
