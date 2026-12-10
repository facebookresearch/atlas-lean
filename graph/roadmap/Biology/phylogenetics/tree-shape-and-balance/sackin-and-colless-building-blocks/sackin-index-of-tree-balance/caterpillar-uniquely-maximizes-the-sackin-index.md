# The caterpillar uniquely maximizes the Sackin index

For $n\ge2$, the *caterpillar* $T^{cat}_n$ is the binary tree with $n$ leaves that has exactly one cherry, a pair of leaves with a common parent; $T^{cat}_1$ is the one-vertex tree. For every $n\ge1$, the caterpillar $T^{cat}_n$ is the only [rooted tree](sackin-index.md) with $n$ leaves whose Sackin index is maximal among all rooted trees with $n$ leaves, binary or not (in all of them every vertex that is not a leaf has at least two children). Its Sackin index is

$$
\mathcal S(T^{cat}_n)=\frac{n(n+1)}{2}-1 .
$$

As the caterpillar is binary, it is in particular the only binary tree with $n$ leaves whose Sackin index is maximal among binary trees with $n$ leaves.

## Depends on

- [Sackin index of a rooted tree](sackin-index.md), for rooted trees, binary trees and the Sackin index.

## Proof depends on

- [Minimal and maximal Sackin index for given numbers of leaves and inner vertices](../sackin-index-with-fixed-numbers-of-inner-vertices/extremal-sackin-index-for-given-leaf-and-inner-vertex-counts.md), whose maximum for a fixed number of inner vertices the proof maximizes once more.

## Expansion

A rooted tree with $n\ge2$ leaves has some number $m$ of inner vertices with $1\le m\le n-1$, and $m=n-1$ exactly when it is binary. For fixed $n$ and $m$ the largest Sackin index is $nm-(m-1)m/2$, attained by exactly one tree, and this bound increases strictly with $m$, since raising $m$ by one adds $n-m>0$. So the maximum over all rooted trees is attained only with $m=n-1$, by the caterpillar, whose leaf depths $1,2,\ldots,n-1,n-1$ sum to $\frac{n(n+1)}{2}-1$; for $n=1$ both sides are $0$. The condition on the children matters: inserting vertices with exactly one child makes leaves deeper, and without the condition the Sackin index would be unbounded.

## Sources

- M. Fischer, [“Extremal values of the Sackin tree balance index”](https://doi.org/10.1007/s00026-021-00539-2), *Annals of Combinatorics* 25 (2021), 515–541: Section 2 (p. 520), for the caterpillar, with $T^{cat}_1$ the one-vertex tree; Section 3.1, Theorem 1 (p. 523), for binary trees and the value; Section 4.1, Theorem 4 and Remark 6 (p. 531), for all rooted trees and the role of the excluded vertices. The statements and their numbering are the same in [arXiv:1801.10418v6](https://arxiv.org/abs/1801.10418v6).
