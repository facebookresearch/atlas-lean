# COVERING BY COMPLETE BIPARTITE SUBGRAPHS is NP-complete

The COVERING BY COMPLETE BIPARTITE SUBGRAPHS decision problem belongs to NP, and every decision problem in NP has a polynomial-time many-one reduction to it.

Here NP-complete means: in NP and NP-hard, that is, every decision problem in NP reduces to it by a polynomial-time many-one reduction.

The proof has two independent parts: [COVERING BY COMPLETE BIPARTITE SUBGRAPHS belongs to NP](covering-by-complete-bipartite-subgraphs-4-2.md), and [SAT reduces to COVERING BY COMPLETE BIPARTITE SUBGRAPHS](sat-dec-poly-many-one-red-covering-by-co.md), a reduction in the direction from SAT to this problem. Since SAT is NP-complete and NP-hardness transfers along polynomial-time many-one reductions, the reduction gives NP-hardness.

## Depends on

- [COVERING BY COMPLETE BIPARTITE SUBGRAPHS as a decision problem](covering-by-complete-bipartite-subgraphs-3.md)
- [NP-complete decision problems](../../../structural-complexity/time-and-space-classes/mahaney-s-theorem/npcomplete.md)

## Proof depends on

- [COVERING BY COMPLETE BIPARTITE SUBGRAPHS belongs to NP](covering-by-complete-bipartite-subgraphs-4-2.md)
- [SAT reduces to COVERING BY COMPLETE BIPARTITE SUBGRAPHS](sat-dec-poly-many-one-red-covering-by-co.md)
- [Cook–Levin theorem](../../../structural-complexity/cook-levin-and-np-theory/polynomial-time-verifier-for-sat/part-08/cook-levin-sat-np-complete.md)
- [NP-hardness transfers along reductions](../../../np-hard-problems-beyond-graphs/k-sat-and-monotone-satisfiability/3-satisfiability/np-hard-of-poly-many-one-red.md)

## Sources

- M. R. Garey and D. S. Johnson, *Computers and Intractability: A Guide to the Theory of NP-Completeness*, W. H. Freeman (1979), problem [GT18] COVERING BY COMPLETE BIPARTITE SUBGRAPHS.
- J. Orlin, "Contentment in graph theory: covering graphs with cliques", Indagationes Mathematicae (Proceedings) 80 (1977), 406-424, doi:10.1016/1385-7258(77)90055-5 (NP-complete already for bipartite graphs).
