# 3-COLORABILITY OF PLANAR GRAPHS OF MAXIMUM DEGREE 4 is NP-complete

The decision problem 3-COLORABILITY OF PLANAR GRAPHS OF MAXIMUM DEGREE 4 belongs to NP, and every decision problem in NP has a polynomial-time many-one reduction to it.

Here NP-complete means: in NP and NP-hard, that is, every decision problem in NP reduces to it by a polynomial-time many-one reduction.

The proof has two independent parts: [PLANAR GRAPH 3-COLORABILITY (maximum degree 4) belongs to NP](planar-degree-four-three-colorability-me.md), and [SAT reduces to PLANAR GRAPH 3-COLORABILITY (maximum degree 4)](sat-dec-poly-many-one-red-planar-degree.md), a reduction in the direction from SAT to this problem. Since SAT is NP-complete and NP-hardness transfers along polynomial-time many-one reductions, the reduction gives NP-hardness.

## Depends on

- [3-COLORABILITY OF PLANAR GRAPHS OF MAXIMUM DEGREE 4 as a decision problem](planar-degree-four-three-colorability-de.md)
- [NP-complete decision problems](../../../structural-complexity/time-and-space-classes/mahaney-s-theorem/npcomplete.md)

## Proof depends on

- [PLANAR GRAPH 3-COLORABILITY (maximum degree 4) belongs to NP](planar-degree-four-three-colorability-me.md)
- [SAT reduces to PLANAR GRAPH 3-COLORABILITY (maximum degree 4)](sat-dec-poly-many-one-red-planar-degree.md)
- [Cook–Levin theorem](../../../structural-complexity/cook-levin-and-np-theory/polynomial-time-verifier-for-sat/part-08/cook-levin-sat-np-complete.md)
- [NP-hardness transfers along reductions](../../../np-hard-problems-beyond-graphs/k-sat-and-monotone-satisfiability/3-satisfiability/np-hard-of-poly-many-one-red.md)

## Sources

- M. R. Garey and D. S. Johnson, *Computers and Intractability: A Guide to the Theory of NP-Completeness*, W. H. Freeman (1979), problem [GT4] GRAPH K-COLORABILITY (comment: NP-complete for $K = 3$ and planar graphs with no vertex degree exceeding 4).
- M. R. Garey, D. S. Johnson and L. Stockmeyer, "Some simplified NP-complete graph problems", Theoretical Computer Science 1(3) (1976), 237-267, doi:10.1016/0304-3975(76)90059-1.
- L. Stockmeyer, "Planar 3-colorability is polynomial complete", ACM SIGACT News 5(3) (1973), 19-25, doi:10.1145/1008293.1008294.
