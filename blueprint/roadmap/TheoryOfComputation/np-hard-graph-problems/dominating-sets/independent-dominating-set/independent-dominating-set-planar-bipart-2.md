# INDEPENDENT DOMINATING SET ON PLANAR BIPARTITE SUBCUBIC GRAPHS OF GIRTH AT LEAST 9 is NP-complete

The decision problem INDEPENDENT DOMINATING SET ON PLANAR BIPARTITE SUBCUBIC GRAPHS OF GIRTH AT LEAST 9 belongs to NP, and every decision problem in NP has a polynomial-time many-one reduction to it.

Here NP-complete means: in NP and NP-hard, that is, every decision problem in NP reduces to it by a polynomial-time many-one reduction.

The proof has two independent parts: [INDEPENDENT DOMINATING SET on planar bipartite subcubic graphs of girth at least 9 belongs to NP](independent-dominating-set-planar-bipart-2-2.md), and [SAT reduces to INDEPENDENT DOMINATING SET on planar bipartite subcubic graphs of girth at least 9](sat-dec-poly-many-one-red-independent-do-3.md), a reduction in the direction from SAT to this problem. Since SAT is NP-complete and NP-hardness transfers along polynomial-time many-one reductions, the reduction gives NP-hardness.

## Depends on

- [INDEPENDENT DOMINATING SET ON PLANAR BIPARTITE SUBCUBIC GRAPHS OF GIRTH AT LEAST 9 as a decision problem](independent-dominating-set-planar-bipart.md)
- [NP-complete decision problems](../../../structural-complexity/time-and-space-classes/mahaney-s-theorem/npcomplete.md)

## Proof depends on

- [INDEPENDENT DOMINATING SET on planar bipartite subcubic graphs of girth at least 9 belongs to NP](independent-dominating-set-planar-bipart-2-2.md)
- [SAT reduces to INDEPENDENT DOMINATING SET on planar bipartite subcubic graphs of girth at least 9](sat-dec-poly-many-one-red-independent-do-3.md)
- [Cook–Levin theorem](../../../structural-complexity/cook-levin-and-np-theory/polynomial-time-verifier-for-sat/part-08/cook-levin-sat-np-complete.md)
- [NP-hardness transfers along reductions](../../../np-hard-problems-beyond-graphs/k-sat-and-monotone-satisfiability/3-satisfiability/np-hard-of-poly-many-one-red.md)

## Sources

- I. E. Zverovich and V. E. Zverovich, "An induced subgraph characterization of domination perfect graphs", Journal of Graph Theory 20(3) (1995), 375-395, doi:10.1002/jgt.3190200313.
- ISGCI, Information System on Graph Classes and their Inclusions, class bipartite ∩ girth >= 9 ∩ maximum degree 3 ∩ planar (gc_1226, https://www.graphclasses.org/classes/gc_1226.html), problem Independent dominating set.
- M. R. Garey and D. S. Johnson, *Computers and Intractability: A Guide to the Theory of NP-Completeness*, W. H. Freeman (1979), p. 190, problem [GT2] DOMINATING SET, comment: "Also NP-complete if V' is required to be both a dominating set and an independent set."
