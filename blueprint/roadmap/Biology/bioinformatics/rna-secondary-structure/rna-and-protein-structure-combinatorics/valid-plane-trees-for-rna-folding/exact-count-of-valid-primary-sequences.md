# Exact count of valid primary sequences

This page counts the words of length $2n$ over a complementary alphabet of size $2m$ that fold into at least one plane tree in which every edge joins two complementary letters. The count is given as an explicit sum over compositions of $n$.

Let $\mathcal A$ be a complementary alphabet of size $2m$. Its letters come in $m$ complementary pairs $B,\overline B$, and each letter has exactly one complement. A word $P$ of length $2n$ over $\mathcal A$ is a *valid primary sequence* if it admits at least one [$P$-valid plane tree](greedy-valid-plane-tree-and-connectivity-of-the-local-move-graph.md), i.e. a non-crossing perfect matching of its positions that pairs only complementary letters; let $\mathcal P(n,m)$ be the set of such words. A composition $\lambda=(\lambda_1,\dots,\lambda_k)\models n$ of $n$ is a sequence of positive integers with $\lambda_1+\dots+\lambda_k=n$, and $k$ is its number of parts. For $r\ge0$, $C_r=\frac{1}{r+1}\binom{2r}{r}$ is the $r$-th Catalan number.

**Theorem.** (Exact count)
$$|\mathcal P(n,m)|=\sum_{\lambda=(\lambda_1,\dots,\lambda_k)\models n}(2m)^k(2m-1)^{n-k}\prod_{i=1}^kC_{\lambda_i-1},$$
where the sum runs over compositions $\lambda$ of $n$ and $C_r$ is the $r$-th Catalan number.

## Depends on

- [Greedy valid plane tree and connectivity of the local-move graph](greedy-valid-plane-tree-and-connectivity-of-the-local-move-graph.md)

## Proof depends on

- [Greedy valid plane tree and connectivity of the local-move graph](greedy-valid-plane-tree-and-connectivity-of-the-local-move-graph.md)

## Expansion

By the greedy characterization, $P$ is valid exactly when the stack reduction $B\overline B\to\varnothing$ empties the word, so valid words are the words of a Dyck-type language with $m$ pairs of complementary letters. Decomposing a valid word into its irreducible blocks (stretches that return to an empty stack) gives a composition $\lambda$ of $n$; each block of $\lambda_i$ pairs has an outer pair with $2m$ letter choices, a Catalan number $C_{\lambda_i-1}$ of inner shapes, and $2m-1$ choices for each inner opening letter, since it may be anything except the complement of the letter below it on the stack.

## Sources

- Frances Black, Elizabeth Drellich, Julianna Tymoczko, "Valid plane trees: Combinatorial models for RNA secondary structures with Watson-Crick base pairs", arXiv:1501.03238 (2015), Theorem 5.2, <https://doi.org/10.48550/arXiv.1501.03238>.
