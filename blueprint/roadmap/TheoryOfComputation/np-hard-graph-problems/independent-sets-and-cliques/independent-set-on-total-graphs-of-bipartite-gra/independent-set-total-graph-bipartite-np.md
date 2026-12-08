# INDEPENDENT SET on total graphs of bipartite graphs is NP-complete

The decision problem INDEPENDENT SET on total graphs of bipartite graphs belongs to NP, and
every decision problem in NP has a polynomial-time many-one reduction to it.

Here NP-complete means: in NP and NP-hard, that is, every decision problem in NP reduces to it by a polynomial-time many-one reduction.

The proof has two independent parts: [INDEPENDENT SET on total graphs of bipartite graphs belongs to NP](independent-set-total-graph-bipartite-me.md), and [SAT reduces to INDEPENDENT SET on total graphs of bipartite graphs](sat-dec-poly-many-one-red-independent-se.md), a reduction in the direction from SAT to this problem. Since SAT is NP-complete and NP-hardness transfers along polynomial-time many-one reductions, the reduction gives NP-hardness.

## Depends on

- [INDEPENDENT SET on total graphs of bipartite graphs as a decision problem](independent-set-total-graph-bipartite-de.md)
- [NP-complete decision problems](../../../structural-complexity/time-and-space-classes/mahaney-s-theorem/npcomplete.md)

## Proof depends on

- [INDEPENDENT SET on total graphs of bipartite graphs belongs to NP](independent-set-total-graph-bipartite-me.md)
- [SAT reduces to INDEPENDENT SET on total graphs of bipartite graphs](sat-dec-poly-many-one-red-independent-se.md)
- [Cook–Levin theorem](../../../structural-complexity/cook-levin-and-np-theory/polynomial-time-verifier-for-sat/part-08/cook-levin-sat-np-complete.md)
- [NP-hardness transfers along reductions](../../../np-hard-problems-beyond-graphs/k-sat-and-monotone-satisfiability/3-satisfiability/np-hard-of-poly-many-one-red.md)

## Sources

- M. R. Garey and D. S. Johnson, *Computers and Intractability: A Guide to the Theory of NP-Completeness*, W. H. Freeman (1979), problem [GT20] INDEPENDENT SET, comment: "Remains NP-complete … for total graphs of bipartite graphs [Yannakakis and Gavril, 1978]".
- M. Yannakakis and F. Gavril, "Edge dominating sets in graphs", SIAM Journal on Applied Mathematics 38(3) (1980), 364-372, doi:10.1137/0138030.
