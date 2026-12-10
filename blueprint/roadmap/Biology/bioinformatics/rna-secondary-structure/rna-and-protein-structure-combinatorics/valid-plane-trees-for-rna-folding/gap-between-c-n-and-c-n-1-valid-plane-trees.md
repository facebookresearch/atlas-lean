# Gap between $C_n$ and $C_{n-1}$ valid plane trees

This page asks how close to the Catalan number $C_n$ the number of valid plane trees of a word of length $2n$ over a complementary alphabet can be without being equal to it.

Let $\mathcal A$ be a complementary alphabet of size $2m$. Its letters come in $m$ complementary pairs $B,\overline B$, and each letter has exactly one complement. Let $P=p_1p_2\cdots p_{2n}$ be a word of length $2n$ over $\mathcal A$. A plane tree with $n$ edges, with its half-edges labelled $1,\dots,2n$ counterclockwise from the root, is a [$P$-valid plane tree](greedy-valid-plane-tree-and-connectivity-of-the-local-move-graph.md) if, for each edge $e(i,j)$, the letters $p_i$ and $p_j$ are complementary. Equivalently, it is a non-crossing perfect matching of the positions of $P$ that pairs only complementary letters. These trees are the *valid plane trees* of $P$. For $r\ge0$, $C_r=\frac{1}{r+1}\binom{2r}{r}$ is the $r$-th Catalan number, which is the number of plane trees with $r$ edges.

**Proposition.** (Gap in the number of valid trees) If a word of length $2n$ has $k$ valid plane trees with $k\neq C_n$, then $k\le C_{n-1}$.

## Depends on

- [Greedy valid plane tree and connectivity of the local-move graph](greedy-valid-plane-tree-and-connectivity-of-the-local-move-graph.md)

## Proof depends on

None.

## Expansion

The extreme case $k=C_n$ (every plane tree valid) requires all odd positions to carry one letter and all even positions its complement, and the next achievable value is $C_{n-1}$.

## Sources

- Frances Black, Elizabeth Drellich, Julianna Tymoczko, "Valid plane trees: Combinatorial models for RNA secondary structures with Watson-Crick base pairs", arXiv:1501.03238 (2015), Proposition 4.3, <https://doi.org/10.48550/arXiv.1501.03238>.
