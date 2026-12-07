# PRECOLORING EXTENSION ON INTERVAL GRAPHS is NP-complete

The decision problem PRECOLORING EXTENSION ON INTERVAL GRAPHS belongs to NP, and every decision problem in NP has a polynomial-time many-one reduction to it.

Here NP-complete means: in NP and NP-hard, that is, every decision problem in NP reduces to it by a polynomial-time many-one reduction.

The proof has two independent parts: [PRECOLORING EXTENSION ON INTERVAL GRAPHS belongs to NP](precoloring-extension-interval-graphs-me.md), and [SAT reduces to PRECOLORING EXTENSION ON INTERVAL GRAPHS](sat-dec-poly-many-one-red-precoloring-ex.md), a reduction in the direction from SAT to this problem. Since SAT is NP-complete and NP-hardness transfers along polynomial-time many-one reductions, the reduction gives NP-hardness.

## Depends on

- [PRECOLORING EXTENSION ON INTERVAL GRAPHS as a decision problem](precoloring-extension-interval-graphs-de.md)
- [NP-complete decision problems](../../../structural-complexity/time-and-space-classes/mahaney-s-theorem/npcomplete.md)

## Proof depends on

- [PRECOLORING EXTENSION ON INTERVAL GRAPHS belongs to NP](precoloring-extension-interval-graphs-me.md)
- [SAT reduces to PRECOLORING EXTENSION ON INTERVAL GRAPHS](sat-dec-poly-many-one-red-precoloring-ex.md)
- [Cook–Levin theorem](../../../structural-complexity/cook-levin-and-np-theory/polynomial-time-verifier-for-sat/part-08/cook-levin-sat-np-complete.md)
- [NP-hardness transfers along reductions](../../../np-hard-problems-beyond-graphs/k-sat-and-monotone-satisfiability/3-satisfiability/np-hard-of-poly-many-one-red.md)

## Sources

- M. Biró, M. Hujter, and Zs. Tuza, "Precoloring extension. I. Interval graphs", Discrete Mathematics 100(1-3) (1992), 267-279, doi:10.1016/0012-365X(92)90646-W.
- D. Marx, *Graph Coloring with Local and Global Constraints*, Ph.D. thesis, Budapest University of Technology and Economics (2004), Chapter 3 (records the result of Biró, Hujter, and Tuza).
