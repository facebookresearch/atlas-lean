# Radius-one flip-width and degeneracy

A class $\mathcal C$ of finite simple graphs has bounded degeneracy if and only if it is weakly sparse and there is a constant $k$ such that $\mathrm{fw}_1(G)\le k$ for every $G\in\mathcal C$.

For the forward direction, choose a vertex order with at most $d$ earlier neighbors per vertex. At the runner's vertex $v$, isolate $v$ and all its earlier neighbors. To isolate a set $S$ of at most $d+1$ vertices, give each its own part and group the remaining vertices by their neighborhoods in $S$. Flipping just the complete pairs incident with these singletons deletes exactly the edges incident with $S$, using at most $d+1+2^{d+1}$ parts. At radius one any runner who escapes must therefore move to a later vertex: even the previous flip only deleted edges. This cannot continue in a finite order. Also, $K_{d+1,d+1}$ cannot occur, since the last vertex of such a biclique has at least $d+1$ earlier neighbors.

In the reverse direction, excluding $K_{t,t}$ makes a radius-one width bound force a low-degree vertex in every nonempty induced subgraph. This is the step that fails on large cliques.

## Remarks

Bounded **arboricity** is an equivalent way to express the degeneracy condition, not equality of the two parameters. In a $d$-degeneracy order, every nonempty $m$-vertex induced subgraph has at most $d(m-1)$ edges: count each edge at its later endpoint, skipping the first vertex. The Nash–Williams criterion then gives arboricity at most $d$. Conversely, if the edges are the union of $a\ge 1$ forests, each such subgraph has at most $a(m-1)$ edges and hence a vertex of degree less than $2a$. Arboricity zero means the graph is edgeless. Toruńczyk states the characterization in terms of degeneracy.

## Depends on

- [Degenerate graph](../../../graph-coloring/part-01/degeneracy-and-greedy-coloring/is-degenerate.md)
- [Weak sparsity](weak-sparsity.md)
- [Flip-width](../flip-width.md)

## Proof depends on

- [Degenerate graphs have degeneracy orderings](../../../graph-coloring/part-01/degeneracy-and-greedy-coloring/exists-degeneracy-ordering.md)
- [Nash–Williams arboricity theorem](../../../graph-invariants-and-labelings/nash-williams-arboricity-theorem/nash-williams-arboricity.md)

## Expansion

For the reverse implication, state induced-subgraph monotonicity (Lemma 5.7) and the mutual near-twins lemma (Lemma 5.20). In a sufficiently large induced subgraph the latter supplies $t$ vertices with nearly equal neighborhoods; if they all have large degree, their common neighbors give the forbidden biclique (Theorem 6.1).

## Sources

- S. Toruńczyk, *Flip-width: Cops and Robber on dense graphs*, FOCS 2023; full version arXiv:2302.00352v3, Theorem 2.5(1), Theorem 4.4, Lemma 5.5 and Theorem 6.1.
- C. St. J. A. Nash-Williams, *Decomposition of finite graphs into forests*, J. London Math. Soc. 39 (1964), 12, for the arboricity criterion used in the reformulation.
