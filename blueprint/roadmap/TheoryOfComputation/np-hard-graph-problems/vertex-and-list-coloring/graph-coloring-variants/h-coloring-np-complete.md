# H-COLORING is NP-complete for every fixed simple non-bipartite H

For every pattern $H = (m, hs)$ that is a simple edge list on $m$ vertices and not bipartite, the decision problem H-COLORING belongs to NP, and every decision problem in NP has a polynomial-time many-one reduction to it.

Here NP-complete means: in NP and NP-hard, that is, every decision problem in NP reduces to it by a polynomial-time many-one reduction.

The proof has two independent parts: [H-COLORING belongs to NP for every fixed non-bipartite `H`](h-coloring-mem-np.md), and [SAT reduces to H-COLORING for every fixed non-bipartite `H`](sat-dec-poly-many-one-red-h-coloring.md), a reduction in the direction from SAT to this problem. Since SAT is NP-complete and NP-hardness transfers along polynomial-time many-one reductions, the reduction gives NP-hardness.

## Depends on

- [H-COLORING as a decision problem](h-coloring-dec.md)
- [Valid H-COLORING patterns](valid-pattern.md)
- [NP-complete decision problems](../../../structural-complexity/time-and-space-classes/mahaney-s-theorem/npcomplete.md)

## Proof depends on

- [H-COLORING belongs to NP for every fixed non-bipartite `H`](h-coloring-mem-np.md)
- [SAT reduces to H-COLORING for every fixed non-bipartite `H`](sat-dec-poly-many-one-red-h-coloring.md)
- [Cook–Levin theorem](../../../structural-complexity/cook-levin-and-np-theory/polynomial-time-verifier-for-sat/part-08/cook-levin-sat-np-complete.md)
- [NP-hardness transfers along reductions](../../../np-hard-problems-beyond-graphs/k-sat-and-monotone-satisfiability/3-satisfiability/np-hard-of-poly-many-one-red.md)

## Sources

- P. Hell and J. Nešetřil, "On the complexity of H-coloring", Journal of Combinatorial Theory, Series B 48 (1990), 92-110, doi:10.1016/0095-8956(90)90132-J.
