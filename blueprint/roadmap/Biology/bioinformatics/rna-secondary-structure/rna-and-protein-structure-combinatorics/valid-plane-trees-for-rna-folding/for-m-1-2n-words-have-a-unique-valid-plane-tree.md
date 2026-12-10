# For $m=1$, $2n$ words have a unique valid plane tree

This page asks how many words of length $2n$ over a complementary alphabet with a single pair of letters have exactly one valid plane tree.

Let $\mathcal A$ be a complementary alphabet of size $2m$. Its letters come in $m$ complementary pairs $B,\overline B$, and each letter has exactly one complement. For $m=1$, this gives $\mathcal A=\{B,\overline B\}$. Let $P=p_1p_2\cdots p_{2n}$ be a word of length $2n$ over $\mathcal A$. A plane tree with $n$ edges, with its half-edges labelled $1,\dots,2n$ counterclockwise from the root, is a [$P$-valid plane tree](greedy-valid-plane-tree-and-connectivity-of-the-local-move-graph.md) if, for each edge $e(i,j)$, the letters $p_i$ and $p_j$ are complementary. Equivalently, it is a non-crossing perfect matching of the positions of $P$ that pairs only complementary letters. These trees are the *valid plane trees* of $P$.

**Proposition.** Among the words of length $2n$ over $\mathcal A$, for $m=1$ exactly $2n$ words have a unique valid plane tree.

## Depends on

- [Greedy valid plane tree and connectivity of the local-move graph](greedy-valid-plane-tree-and-connectivity-of-the-local-move-graph.md)

## Proof depends on

None.

## Sources

- Frances Black, Elizabeth Drellich, Julianna Tymoczko, "Valid plane trees: Combinatorial models for RNA secondary structures with Watson-Crick base pairs", arXiv:1501.03238 (2015), Proposition 4.6, <https://doi.org/10.48550/arXiv.1501.03238>.
