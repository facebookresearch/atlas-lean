# ACHROMATIC NUMBER on complements of bipartite graphs is NP-complete

The decision problem ACHROMATIC NUMBER on complements of bipartite graphs belongs to NP, and every decision problem in NP has a polynomial-time many-one reduction to it.

For a bipartite graph $H$, a proper coloring of its complement partitions the vertices into singleton classes and disjoint edges of $H$. Every class of size two has adjacent representatives in the complement with every other class, since it meets both sides of the bipartition. Thus the coloring is complete exactly when no two unmatched vertices are adjacent in $H$, that is, when the paired edges form a maximal matching. A matching of size $s$ on $n$ vertices gives $n-s$ colors.

Here NP-complete means: in NP and NP-hard, that is, every decision problem in NP reduces to it by a polynomial-time many-one reduction.

The proof has two independent parts: [ACHROMATIC NUMBER belongs to NP for complements of bipartite graphs](achromatic-number-co-bipartite-mem-np.md), and [SAT reduces to ACHROMATIC NUMBER for complements of bipartite graphs](sat-dec-poly-many-one-red-achromatic-num.md), a reduction in the direction from SAT to this problem. Since SAT is NP-complete and NP-hardness transfers along polynomial-time many-one reductions, the reduction gives NP-hardness.

## Depends on

- [ACHROMATIC NUMBER on complements of bipartite graphs as a decision problem](achromatic-number-co-bipartite-dec.md)
- [NP-complete decision problems](../../../structural-complexity/time-and-space-classes/mahaney-s-theorem/npcomplete.md)

## Proof depends on

- [ACHROMATIC NUMBER belongs to NP for complements of bipartite graphs](achromatic-number-co-bipartite-mem-np.md)
- [SAT reduces to ACHROMATIC NUMBER for complements of bipartite graphs](sat-dec-poly-many-one-red-achromatic-num.md)
- [Cook–Levin theorem](../../../structural-complexity/cook-levin-and-np-theory/polynomial-time-verifier-for-sat/part-08/cook-levin-sat-np-complete.md)
- [NP-hardness transfers along reductions](../../../np-hard-problems-beyond-graphs/k-sat-and-monotone-satisfiability/3-satisfiability/np-hard-of-poly-many-one-red.md)

## Sources

- Michael R. Garey and David S. Johnson, *Computers and Intractability: A Guide to the Theory of NP-Completeness*, W. H. Freeman (1979), problem [GT5] ACHROMATIC NUMBER.
- M. Yannakakis and F. Gavril, "Edge dominating sets in graphs", *SIAM Journal on Applied Mathematics* 38 (1980), 364-372, doi:10.1137/0138030.
