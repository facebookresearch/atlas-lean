# DOMINATING SET ON PLANAR GRAPHS OF MAXIMUM DEGREE 3 is NP-complete

The decision problem DOMINATING SET ON PLANAR GRAPHS OF MAXIMUM DEGREE 3 belongs to NP, and every decision problem in NP has a polynomial-time many-one reduction to it.

Here NP-complete means: in NP and NP-hard, that is, every decision problem in NP reduces to it by a polynomial-time many-one reduction.

The proof has two independent parts: [DOMINATING SET on planar graphs of maximum degree 3 belongs to NP](part-01/dominating-set-planar-max-degree-three-m.md), and [SAT reduces to DOMINATING SET on planar graphs of maximum degree 3](part-01/sat-dec-poly-many-one-red-dominating-set-16.md), a reduction in the direction from SAT to this problem. Since SAT is NP-complete and NP-hardness transfers along polynomial-time many-one reductions, the reduction gives NP-hardness.

## Depends on

- [DOMINATING SET ON PLANAR GRAPHS OF MAXIMUM DEGREE 3 as a decision problem](dominating-set-planar-max-degree-three-d.md)
- [NP-complete decision problems](../../../structural-complexity/time-and-space-classes/mahaney-s-theorem/npcomplete.md)

## Proof depends on

- [DOMINATING SET on planar graphs of maximum degree 3 belongs to NP](part-01/dominating-set-planar-max-degree-three-m.md)
- [SAT reduces to DOMINATING SET on planar graphs of maximum degree 3](part-01/sat-dec-poly-many-one-red-dominating-set-16.md)
- [Cook–Levin theorem](../../../structural-complexity/cook-levin-and-np-theory/polynomial-time-verifier-for-sat/part-08/cook-levin-sat-np-complete.md)
- [NP-hardness transfers along reductions](../../../np-hard-problems-beyond-graphs/k-sat-and-monotone-satisfiability/3-satisfiability/np-hard-of-poly-many-one-red.md)

## Sources

- M. R. Garey and D. S. Johnson, *Computers and Intractability: A Guide to the Theory of NP-Completeness*, W. H. Freeman (1979), problem [GT2] DOMINATING SET, p. 190, comment: "Remains NP-complete for planar graphs with maximum vertex degree 3" (credited there to [Garey and Johnson, unpublished]).
- I. E. Zverovich and V. E. Zverovich, "An induced subgraph characterization of domination perfect graphs", Journal of Graph Theory 20 (1995), 375-395, doi:10.1002/jgt.3190200313 (NP-completeness on planar bipartite graphs of maximum degree 3 and girth at least 9, a subclass, as recorded by ISGCI for class `gc_1226`).
