# INTERVAL EDGE-COLORABILITY OF BIPARTITE GRAPHS is NP-complete

The decision problem INTERVAL EDGE-COLORABILITY OF BIPARTITE GRAPHS belongs to NP, and every decision problem in NP has a polynomial-time many-one reduction to it.

Here NP-complete means: in NP and NP-hard, that is, every decision problem in NP reduces to it by a polynomial-time many-one reduction.

The proof has two independent parts: [INTERVAL EDGE-COLORABILITY OF BIPARTITE GRAPHS belongs to NP](interval-edge-colorability-bipartite-mem.md), and [SAT reduces to INTERVAL EDGE-COLORABILITY OF BIPARTITE GRAPHS](sat-dec-poly-many-one-red-interval-edge.md), a reduction in the direction from SAT to this problem. Since SAT is NP-complete and NP-hardness transfers along polynomial-time many-one reductions, the reduction gives NP-hardness.

## Depends on

- [INTERVAL EDGE-COLORABILITY OF BIPARTITE GRAPHS as a decision problem](interval-edge-colorability-bipartite-dec.md)
- [NP-complete decision problems](../../../structural-complexity/time-and-space-classes/mahaney-s-theorem/npcomplete.md)

## Proof depends on

- [INTERVAL EDGE-COLORABILITY OF BIPARTITE GRAPHS belongs to NP](interval-edge-colorability-bipartite-mem.md)
- [SAT reduces to INTERVAL EDGE-COLORABILITY OF BIPARTITE GRAPHS](sat-dec-poly-many-one-red-interval-edge.md)
- [Cook–Levin theorem](../../../structural-complexity/cook-levin-and-np-theory/polynomial-time-verifier-for-sat/part-08/cook-levin-sat-np-complete.md)
- [NP-hardness transfers along reductions](../../../np-hard-problems-beyond-graphs/k-sat-and-monotone-satisfiability/3-satisfiability/np-hard-of-poly-many-one-red.md)

## Sources

- S. V. Sevast'janov, "Interval colorability of the edges of a bipartite graph", Metody Diskretnogo Analiza 50 (1990), 61-72 (in Russian).
- C. J. Casselgren and P. A. Petrosyan, "Improper interval edge colorings of graphs", Discrete Applied Mathematics 305 (2021), 164-178, doi:10.1016/j.dam.2021.08.038 (Section 1: the definition of an interval coloring, and "it is an NP-complete problem to determine whether a bipartite graph has an interval coloring", citing Sevast'janov).
- A. S. Asratian and R. R. Kamalian, "Investigation on interval edge-colorings of graphs", Journal of Combinatorial Theory, Series B 62 (1994), 34-43, doi:10.1006/jctb.1994.1053 (the notion of an interval edge coloring).
