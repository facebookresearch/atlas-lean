# Number of binary tree shapes with minimal Sackin index

Let $s(n)$ be the number of binary [rooted trees](sackin-index.md) with $n$ leaves, counted up to isomorphism, whose Sackin index is minimal among binary trees with $n$ leaves, and let $k=\lceil\log_2 n\rceil$. Then $s(1)=1$, and for $n\ge2$

$$
s(n)=\sum_{\substack{n_a+n_b=n\\ n/2<n_a\le 2^{k-1},\; n_b\ge 2^{k-2}}} s(n_a)\,s(n_b)+f(n),\qquad f(n)=\begin{cases}0,& n\text{ odd},\\ \binom{s(n/2)+1}{2},& n\text{ even},\end{cases}
$$

where the sum runs over the pairs of positive integers $(n_a,n_b)$ with these properties.

## Depends on

- [Sackin index of a rooted tree](sackin-index.md), for binary trees, their isomorphism classes and the Sackin index.

## Proof depends on

- [Recursive characterization of binary trees with minimal Sackin index](recursive-characterization-of-sackin-minimal-binary-trees.md), which gives the root splits and pending subtrees of a minimizer.

## Expansion

For $n\ge2$ a minimizer splits at the root into minimizers on $n_a\ge n_b$ leaves with $n_a\le2^{k-1}$ and $n_b\ge2^{k-2}$. A split with $n_a>n_b$ contributes $s(n_a)\,s(n_b)$ trees. When $n_a=n_b=n/2$ the two pending subtrees form an unordered pair of minimizers on $n/2$ leaves, possibly equal, which gives $\binom{s(n/2)+1}{2}$. For $n=1,\ldots,16$ the values of $s(n)$ are $1,1,1,1,1,2,1,1,1,3,3,5,3,3,1,1$. These numbers count shapes; the [ordered binary trees with minimal Sackin index](number-of-ordered-binary-trees-with-minimal-sackin-index.md) are counted differently, and for $n=5$ there are one shape and four ordered trees.

## Sources

- M. Fischer, [“Extremal values of the Sackin tree balance index”](https://doi.org/10.1007/s00026-021-00539-2), *Annals of Combinatorics* 25 (2021), 515–541: Section 3.1, Theorem 3 (p. 527), and Remark 5 (p. 530) for the values. The statements and their numbering are the same in [arXiv:1801.10418v6](https://arxiv.org/abs/1801.10418v6).
