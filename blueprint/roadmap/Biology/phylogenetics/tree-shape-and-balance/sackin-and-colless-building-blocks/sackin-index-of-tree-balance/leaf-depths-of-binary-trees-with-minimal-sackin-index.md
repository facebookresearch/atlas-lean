# Leaf depths of binary trees with minimal Sackin index

Let $n\ge1$, let $k=\lceil\log_2 n\rceil$, and let $T$ be a binary tree with $n$ leaves. Then the [Sackin index](sackin-index.md) of $T$ is minimal among binary trees with $n$ leaves if and only if either $n=2^k$ and every leaf of $T$ has depth $k$, or $n<2^k$ and the leaves of $T$ have exactly the two depths $k-1$ and $k$.

## Depends on

- [Sackin index of a rooted tree](sackin-index.md), for binary trees, leaf depths and the Sackin index.

## Proof depends on

None.

## Expansion

For a binary tree with $n$ leaves, $\mathcal S(T)=i(T)+2(n-1)$, where $i(T)$ is the sum of the depths of its $n-1$ inner vertices, so it suffices to minimize $i(T)$. For $n\ge2$, at most $2^j$ vertices have depth $j$, so $i(T)$ is minimal exactly when the inner vertices fill the depths $0,1,\ldots,k-2$ completely and the remaining $n-2^{k-1}$ of them have depth $k-1$. This is the condition that every leaf has depth $k-1$ or $k$; when $n=2^k$ it leaves all leaves at depth $k$, which describes the fully balanced tree. For $n\ge2$, the same description is the case $m=n-1$ of the [minimal Sackin index for given numbers of leaves and inner vertices](../sackin-index-with-fixed-numbers-of-inner-vertices/extremal-sackin-index-for-given-leaf-and-inner-vertex-counts.md), since the trees with $n$ leaves and $n-1$ inner vertices are the binary ones.

## Sources

- M. Fischer, [“Extremal values of the Sackin tree balance index”](https://doi.org/10.1007/s00026-021-00539-2), *Annals of Combinatorics* 25 (2021), 515–541: Section 3.1, Theorem 2 (p. 525), and Lemma 2 (p. 522) for the identity used in its proof. The statements and their numbering are the same in [arXiv:1801.10418v6](https://arxiv.org/abs/1801.10418v6).
