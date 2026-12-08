# BIPARTITE EDGE COLORING WITH CONFLICT PARTITION is NP-complete

The decision problem BIPARTITE EDGE COLORING WITH CONFLICT PARTITION belongs to NP, and every decision problem in NP has a polynomial-time many-one reduction to it.

Here NP-complete means: in NP and NP-hard, that is, every decision problem in NP reduces to it by a polynomial-time many-one reduction.

The proof has two independent parts: [BIPARTITE EDGE COLORING WITH CONFLICT PARTITION belongs to NP](bipartite-edge-coloring-conflict-partiti-4-2.md), and [SAT reduces to BIPARTITE EDGE COLORING WITH CONFLICT PARTITION](sat-dec-poly-many-one-red-bipartite-edge.md), a reduction in the direction from SAT to this problem. Since SAT is NP-complete and NP-hardness transfers along polynomial-time many-one reductions, the reduction gives NP-hardness.

## Depends on

- [BIPARTITE EDGE COLORING WITH CONFLICT PARTITION as a decision problem](bipartite-edge-coloring-conflict-partiti-3.md)
- [NP-complete decision problems](../../../structural-complexity/time-and-space-classes/mahaney-s-theorem/npcomplete.md)

## Proof depends on

- [BIPARTITE EDGE COLORING WITH CONFLICT PARTITION belongs to NP](bipartite-edge-coloring-conflict-partiti-4-2.md)
- [SAT reduces to BIPARTITE EDGE COLORING WITH CONFLICT PARTITION](sat-dec-poly-many-one-red-bipartite-edge.md)
- [Cook–Levin theorem](../../../structural-complexity/cook-levin-and-np-theory/polynomial-time-verifier-for-sat/part-08/cook-levin-sat-np-complete.md)
- [NP-hardness transfers along reductions](../../../np-hard-problems-beyond-graphs/k-sat-and-monotone-satisfiability/3-satisfiability/np-hard-of-poly-many-one-red.md)

## Sources

- D. S. Johnson, "The NP-completeness column: an ongoing guide", J. Algorithms 5 (1984), 147-160, doi:10.1016/0196-6774(84)90045-2, Section 2, entry CHROMATIC INDEX (reference: A. A. Bertossi, "An NP-complete coloring problem in bipartite graphs", manuscript (1983)).
- D. S. Johnson, "The NP-completeness column: an ongoing guide", J. Algorithms 2 (1981), 393-405, doi:10.1016/0196-6774(81)90037-7, problem [5] CHROMATIC INDEX (the base problem).
