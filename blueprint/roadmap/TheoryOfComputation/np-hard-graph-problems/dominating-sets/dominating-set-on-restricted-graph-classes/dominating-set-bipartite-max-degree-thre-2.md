# DOMINATING SET ON BIPARTITE GRAPHS OF MAXIMUM DEGREE 3 is NP-complete

The decision problem DOMINATING SET ON BIPARTITE GRAPHS OF MAXIMUM DEGREE 3 belongs to NP, and every decision problem in NP has a polynomial-time many-one reduction to it.

Here NP-complete means: in NP and NP-hard, that is, every decision problem in NP reduces to it by a polynomial-time many-one reduction.

The proof has two independent parts: [DOMINATING SET on bipartite graphs of maximum degree 3 belongs to NP](dominating-set-bipartite-max-degree-thre-2-2.md), and [SAT reduces to DOMINATING SET on bipartite graphs of maximum degree 3](sat-dec-poly-many-one-red-dominating-set.md), a reduction in the direction from SAT to this problem. Since SAT is NP-complete and NP-hardness transfers along polynomial-time many-one reductions, the reduction gives NP-hardness.

## Depends on

- [DOMINATING SET ON BIPARTITE GRAPHS OF MAXIMUM DEGREE 3 as a decision problem](dominating-set-bipartite-max-degree-thre.md)
- [NP-complete decision problems](../../../structural-complexity/time-and-space-classes/mahaney-s-theorem/npcomplete.md)

## Proof depends on

- [DOMINATING SET on bipartite graphs of maximum degree 3 belongs to NP](dominating-set-bipartite-max-degree-thre-2-2.md)
- [SAT reduces to DOMINATING SET on bipartite graphs of maximum degree 3](sat-dec-poly-many-one-red-dominating-set.md)
- [Cook–Levin theorem](../../../structural-complexity/cook-levin-and-np-theory/polynomial-time-verifier-for-sat/part-08/cook-levin-sat-np-complete.md)
- [NP-hardness transfers along reductions](../../../np-hard-problems-beyond-graphs/k-sat-and-monotone-satisfiability/3-satisfiability/np-hard-of-poly-many-one-red.md)

## Sources

- M. R. Garey and D. S. Johnson, *Computers and Intractability: A Guide to the Theory of NP-Completeness*, W. H. Freeman (1979), p. 190, problem [GT2] DOMINATING SET, comment: "Remains NP-complete for planar graphs with maximum vertex degree 3" [Garey and Johnson, unpublished].
- I. E. Zverovich and V. E. Zverovich, "An induced subgraph characterization of domination perfect graphs", Journal of Graph Theory 20 (1995), 375-395, doi:10.1002/jgt.3190200313.
- ISGCI, *Information System on Graph Classes and their Inclusions*, class `gc_941` (bipartite ∩ maximum degree 3, https://www.graphclasses.org/classes/gc_941.html), problem Domination: NP-complete, from the subclass bipartite ∩ girth >= 9 ∩ maximum degree 3 ∩ planar (Zverovich and Zverovich 1995).
