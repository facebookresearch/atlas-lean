# Recursive characterization of binary trees with minimal Sackin index

Let $T$ be a binary tree with $n\ge2$ leaves, as for the [Sackin index](sackin-index.md), and write $T=(T_a,T_b)$ for its two maximal pending subtrees, rooted at the two children of the root, with $n_a\ge n_b$ leaves. Let $k=\lceil\log_2 n\rceil$. Then $T$ has minimal Sackin index among binary trees with $n$ leaves if and only if $T_a$ and $T_b$ have minimal Sackin index among binary trees with $n_a$ and $n_b$ leaves respectively, and

$$
n_a-n_b\le\min\{\,n-2^{k-1},\;2^k-n\,\}.
$$

## Depends on

- [Sackin index of a rooted tree](sackin-index.md), for binary trees and the Sackin index.

## Proof depends on

- [Leaf depths of binary trees with minimal Sackin index](leaf-depths-of-binary-trees-with-minimal-sackin-index.md), which describes the minimizers by their leaf depths.

## Expansion

Since $\mathcal S(T)=\mathcal S(T_a)+\mathcal S(T_b)+n$, both pending subtrees of a minimizer are minimizers. The bound on $n_a-n_b$ is equivalent to $n_a\le2^{k-1}$ and $n_b\ge2^{k-2}$. Every leaf of a minimizer has depth $k-1$ or $k$, so every leaf of a pending subtree has depth $k-2$ or $k-1$ below the subtree's root; this forces $n_a\le2^{k-1}$ and $n_b\ge2^{k-2}$. Conversely, under these two bounds every leaf of a minimizer on $n_a$ or on $n_b$ leaves has depth $k-2$ or $k-1$ below its root, so every leaf of $T$ has depth $k-1$ or $k$ and $T$ is a minimizer.

## Sources

- M. Fischer, [“Extremal values of the Sackin tree balance index”](https://doi.org/10.1007/s00026-021-00539-2), *Annals of Combinatorics* 25 (2021), 515–541: Section 3.1, Corollary 2 (p. 530). The statements and their numbering are the same in [arXiv:1801.10418v6](https://arxiv.org/abs/1801.10418v6).
