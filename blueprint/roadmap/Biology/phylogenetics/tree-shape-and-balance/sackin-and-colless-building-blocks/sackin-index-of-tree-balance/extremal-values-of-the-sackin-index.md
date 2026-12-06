# Minimum Sackin index of a binary tree

For every $n\ge1$, with $k=\lceil\log_2 n\rceil$, the smallest [Sackin index](sackin-index.md) of a binary tree with $n$ leaves is

$$
\min_T\mathcal S(T)=n(k+1)-2^k ,
$$

where the minimum is over the binary trees $T$ with $n$ leaves. When $n=2^k$ this equals $k\,2^k$.

## Depends on

- [Sackin index of a rooted tree](sackin-index.md), for binary trees and the Sackin index.

## Proof depends on

- [Leaf depths of binary trees with minimal Sackin index](leaf-depths-of-binary-trees-with-minimal-sackin-index.md), which describes the minimizers by their leaf depths.

## Expansion

For $n=2^k$ a minimizer has all $2^k$ leaves at depth $k$. For $n<2^k$ a minimizer has its leaves at the two depths $k-1$ and $k$ only. In a binary tree the leaf depths satisfy $\sum_x2^{-\delta_x}=1$, so $a$ leaves at depth $k-1$ and $b$ at depth $k$ satisfy $a+b=n$ and $2a+b=2^k$. Hence $a=2^k-n$, $b=2n-2^k$, and the Sackin index is $(k-1)(2^k-n)+k(2n-2^k)=n(k+1)-2^k$. For $n=1,\ldots,8$ the minima are $0,2,5,8,12,16,20,24$.

## Sources

- M. Fischer, [“Extremal values of the Sackin tree balance index”](https://doi.org/10.1007/s00026-021-00539-2), *Annals of Combinatorics* 25 (2021), 515–541: Section 3.1, Theorem 2 (p. 525), its last sentence. The statements and their numbering are the same in [arXiv:1801.10418v6](https://arxiv.org/abs/1801.10418v6).
