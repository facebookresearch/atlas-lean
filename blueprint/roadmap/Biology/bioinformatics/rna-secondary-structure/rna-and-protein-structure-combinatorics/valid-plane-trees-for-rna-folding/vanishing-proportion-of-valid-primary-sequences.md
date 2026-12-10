# Vanishing proportion of valid primary sequences

This page asks what fraction of all words of length $2n$ over a fixed complementary alphabet of size $2m$ admit at least one plane tree whose edges all join complementary letters, as the length grows.

Let $\mathcal A$ be a complementary alphabet of size $2m$. Its letters come in $m$ complementary pairs $B,\overline B$, and each letter has exactly one complement. Let $S(n,m)$ be the set of all $(2m)^{2n}$ words of length $2n$ over $\mathcal A$. A word $P$ is a *valid primary sequence* if it admits at least one [$P$-valid plane tree](greedy-valid-plane-tree-and-connectivity-of-the-local-move-graph.md), i.e. a non-crossing perfect matching of its positions that pairs only complementary letters; let $\mathcal P(n,m)$ be the set of such words.

**Theorem.** (Vanishing proportion) For fixed $m$, $\displaystyle\lim_{n\to\infty}\frac{|\mathcal P(n,m)|}{|S(n,m)|}=0$.

## Depends on

- [Greedy valid plane tree and connectivity of the local-move graph](greedy-valid-plane-tree-and-connectivity-of-the-local-move-graph.md)

## Proof depends on

- [Greedy valid plane tree and connectivity of the local-move graph](greedy-valid-plane-tree-and-connectivity-of-the-local-move-graph.md)

## Expansion

Comparing the number of valid words with $(2m)^{2n}$ shows that the constraint of complementary pairing at every matched position becomes rare as $n$ grows, at a rate depending on $m$: for $m=1$ the valid words are exactly those with equally many copies of the two letters, so the proportion is $\binom{2n}{n}/4^n\sim(\pi n)^{-1/2}$, while for $m\ge2$ it decays exponentially in $n$.

## Sources

- Frances Black, Elizabeth Drellich, Julianna Tymoczko, "Valid plane trees: Combinatorial models for RNA secondary structures with Watson-Crick base pairs", arXiv:1501.03238 (2015), Theorem 5.3, <https://doi.org/10.48550/arXiv.1501.03238>.
