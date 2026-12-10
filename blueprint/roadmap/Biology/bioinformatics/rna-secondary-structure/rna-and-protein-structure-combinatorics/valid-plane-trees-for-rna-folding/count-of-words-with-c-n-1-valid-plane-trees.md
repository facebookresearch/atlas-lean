# Count of words with $C_{n-1}$ valid plane trees

This page counts the words of length $2n$ over a complementary alphabet of size $2m$ that have exactly $C_{n-1}$ valid plane trees, where $C_{n-1}$ is a Catalan number.

Let $\mathcal A$ be a complementary alphabet of size $2m$. Its letters come in $m$ complementary pairs $B,\overline B$, and each letter has exactly one complement. A word $P$ of length $2n$ over $\mathcal A$ is a *valid primary sequence* if it admits at least one [$P$-valid plane tree](greedy-valid-plane-tree-and-connectivity-of-the-local-move-graph.md), i.e. a non-crossing perfect matching of its positions that pairs only complementary letters; let $\mathcal P(n,m)$ be the set of such words. These trees are the *valid plane trees* of $P$. For $r\ge0$, $C_r=\frac{1}{r+1}\binom{2r}{r}$ is the $r$-th Catalan number.

**Theorem.** For $n\ge3$, the number of words in $\mathcal P(n,m)$ with exactly $C_{n-1}$ valid plane trees is $4m(2m-1)n$; at $n=2$ it is $4m(2m-1)$.

This corrects Corollary 4.5 of the source. That corollary prints the count $2m(2m-1)(2n)$ with no range on $n$, and its argument counts each word twice when $n-1=1$.

## Depends on

- [Greedy valid plane tree and connectivity of the local-move graph](greedy-valid-plane-tree-and-connectivity-of-the-local-move-graph.md)

## Proof depends on

- [Gap between $C_n$ and $C_{n-1}$ valid plane trees](gap-between-c-n-and-c-n-1-valid-plane-trees.md)

## Expansion

The value $C_{n-1}$ is attained only by words that deviate in one odd and one even position from the pattern in which all odd positions carry one letter and all even positions its complement.

## Sources

- Frances Black, Elizabeth Drellich, Julianna Tymoczko, "Valid plane trees: Combinatorial models for RNA secondary structures with Watson-Crick base pairs", arXiv:1501.03238 (2015), Corollary 4.5, <https://doi.org/10.48550/arXiv.1501.03238>.
