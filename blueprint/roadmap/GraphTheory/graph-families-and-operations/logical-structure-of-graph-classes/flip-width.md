# Flip-width

Flip-width is a family of graph parameters, one for each radius, defined by a pursuit game in which the pursuer acts by flipping adjacency between parts of a bounded partition; it extends the Cops and Robber description of degeneracy, tree-width and bounded expansion to dense graphs.

Flipping a pair of vertex sets $A, B$ of a graph inverts the adjacency of every pair $a, b$ with $a \in A$ and $b \in B$. For a partition $\mathcal{P}$ of $V(G)$, a $\mathcal{P}$-flip of $G$ is obtained by flipping some pairs of parts of $\mathcal{P}$, possibly a part with itself; a *$k$-flip* of $G$ is a $\mathcal{P}$-flip for some partition with $|\mathcal{P}| \le k$.

The *flipper game* of radius $r \in \mathbb{N} \cup \{\infty\}$ and width $k \ge 1$ on a graph $G$ is played by flipper and runner. Initially $G_0 = G$ and the runner chooses a vertex $v_0$. In round $i \ge 1$ the flipper announces a $k$-flip $G_i$ of the original graph $G$; knowing $G_i$, the runner moves from $v_{i-1}$ to a vertex $v_i$ along a path of length at most $r$ in the previous graph $G_{i-1}$. The flipper wins when the runner is trapped, that is, when $v_i$ is isolated in $G_i$. The *radius-$r$ flip-width* $\mathrm{fw}_r(G)$ is the least $k$ for which the flipper has a winning strategy, and a graph class $\mathcal{C}$ has *bounded flip-width* if $\sup_{G \in \mathcal{C}} \mathrm{fw}_r(G) < \infty$ for every $r \in \mathbb{N}$.

**Background remarks (not part of the definition).**

- Isolating a vertex $v$ is a $3$-flip: partition the vertices into $\{v\}$, the neighbours of $v$ and the rest, and flip the first two parts. Isolating a set of at most $k$ vertices is a $(k + 2^k)$-flip, so a winning strategy for $k$ cops in the Cops and Robber game of radius $r$ gives the flipper a winning strategy of width $k + 2^k$ in the flipper game of radius $r$.
- For the complement $\overline{G}$ of $G$, $\mathrm{fw}_r(\overline{G}) = \mathrm{fw}_r(G)$ for every $r \in \mathbb{N} \cup \{\infty\}$. Complementing the set of flipped pairs turns a $k$-flip of $G$ into a $k$-flip of $\overline{G}$, so both games offer the flipper the same graphs. They differ only in $G_0$, the graph in which the runner makes the first move; the flipper can remove this difference by announcing $G$, a $1$-flip of $\overline{G}$, in the first round of the game on $\overline{G}$, after which it plays the game on $G$ shifted by one round, and symmetrically.
- If $H$ is an induced subgraph of $G$ then $\mathrm{fw}_r(H) \le \mathrm{fw}_r(G)$, so a class has bounded flip-width exactly when its hereditary closure does.
- The source presents the flip-width parameters as dense analogues of the generalized colouring numbers, and radius-$\infty$ flip-width is functionally equivalent to clique-width, the dense analogue of tree-width.

## Depends on

None.

## Proof depends on

None.

## Expansion

The first three remarks suggest separate lemmas on isolating vertices, taking complements and restricting to induced subgraphs. For the fourth, see item 4 of [the flip-width inclusion theorem](bounded-flip-width-contains-bounded-expansion-and-twin-width.md), which states the class form of the clique-width equivalence. A shared definition of $k$-flips would also serve the flip-breakability page.

## Sources

- S. Toruńczyk, "Flip-width: Cops and Robber on dense graphs", FOCS 2023, 663–700, [doi:10.1109/FOCS57990.2023.00045](https://doi.org/10.1109/FOCS57990.2023.00045); read in the full version [arXiv:2302.00352v3](https://arxiv.org/abs/2302.00352v3) (22 March 2024, [PDF](https://arxiv.org/pdf/2302.00352v3) and TeX source), whose numbering is cited here: Section 2, overview of the flipper game (isolating a vertex by a $3$-flip; monotonicity under induced subgraphs; flip-width parameters as dense analogues of the generalized colouring numbers), Section 5, definitions of flips, $\mathcal{P}$-flips, $k$-flips and the flipper game, Definition 5.2, the simulation of $k$ cops by $(k + 2^k)$-flips, and Example 5.8 (complements); Section 7, opening paragraph (radius-$\infty$ flip-width is functionally equivalent to clique-width, by Theorem 5.17).
