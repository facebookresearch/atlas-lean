# Flip-width

Flip-width is a family of graph parameters, one for each radius, defined by a pursuit game in which the pursuer acts by flipping adjacency between parts of a bounded partition; it extends the Cops and Robber description of degeneracy, tree-width and bounded expansion to dense graphs.

Flipping a pair of vertex sets $A, B$ of a graph inverts the adjacency of every pair $a, b$ with $a \in A$ and $b \in B$. For a partition $\mathcal{P}$ of $V(G)$, a $\mathcal{P}$-flip of $G$ is obtained by flipping some pairs of parts of $\mathcal{P}$, possibly a part with itself; a *$k$-flip* of $G$ is a $\mathcal{P}$-flip for some partition with $|\mathcal{P}| \le k$.

The *flipper game* of radius $r \in \mathbb{N} \cup \{\infty\}$ and width $k \ge 1$ on a graph $G$ is played by flipper and runner. Initially $G_0 = G$ and the runner chooses a vertex $v_0$. In round $i \ge 1$ the flipper announces a $k$-flip $G_i$ of the original graph $G$; knowing $G_i$, the runner moves from $v_{i-1}$ to a vertex $v_i$ along a path of length at most $r$ in the previous graph $G_{i-1}$. The flipper wins when the runner is trapped, that is, when $v_i$ is isolated in $G_i$. The *radius-$r$ flip-width* $\mathrm{fw}_r(G)$ is the least $k$ for which the flipper has a winning strategy, and a graph class $\mathcal{C}$ has *bounded flip-width* if $\sup_{G \in \mathcal{C}} \mathrm{fw}_r(G) < \infty$ for every $r \in \mathbb{N}$.

Isolating a vertex $v$ is a $3$-flip (flip $\{v\}$ with its neighbourhood), so a flipper can imitate $k$ cops; flipping the whole vertex set with itself turns a graph into its complement, so a class and the class of complements have the same flip-width behaviour. Flip-width can only decrease on induced subgraphs, so a class has bounded flip-width exactly when its hereditary closure does. The radius-$\infty$ parameter is the dense analogue of tree-width, and the finite radii are dense analogues of the generalized colouring numbers.

## Depends on

None.

## Proof depends on

None.

## Expansion

The monotonicity under induced subgraphs and the complement remark are small lemmas worth their own pages; a shared definition page for $k$-flips would also serve the flip-breakability page.

## Sources

- S. Toruńczyk, "Flip-width: Cops and Robber on dense graphs", FOCS 2023, 663–700, [doi:10.1109/FOCS57990.2023.00045](https://doi.org/10.1109/FOCS57990.2023.00045); read in the full version [arXiv:2302.00352v3](https://arxiv.org/abs/2302.00352v3), whose numbering is cited here: Section 2, overview of the flipper game and flip-width (including monotonicity under induced subgraphs and the isolation of a vertex by a $3$-flip), and Section 5, Definition 5.2 with the preceding definitions of flips, $\mathcal{P}$-flips, $k$-flips and the flipper game.
