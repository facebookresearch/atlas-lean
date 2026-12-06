# Number of ordered binary trees with minimal Sackin index

An *ordered tree* is a [rooted tree](sackin-index.md) in which the children of each inner vertex carry a left-to-right order; two ordered trees are the same when a root-preserving isomorphism also preserves these orders. An ordered tree is binary when its underlying rooted tree is, and its Sackin index is that of its underlying rooted tree. For $n\ge2$ and $k=\lceil\log_2 n\rceil$, the number of ordered binary trees with $n$ leaves whose Sackin index is minimal among binary trees with $n$ leaves is

$$
\binom{2^{k-1}}{n-2^{k-1}} .
$$

## Depends on

- [Sackin index of a rooted tree](sackin-index.md), for rooted trees, binary trees and the Sackin index.

## Proof depends on

- [Leaf depths of binary trees with minimal Sackin index](leaf-depths-of-binary-trees-with-minimal-sackin-index.md), which describes the minimizers by their leaf depths.

## Expansion

For $n\ge2$, the binary minimizers are the trees obtained from the fully balanced tree with $2^{k-1}$ leaves by replacing $n-2^{k-1}$ of its leaves with cherries. In an ordered tree the leaves of that fully balanced tree are told apart by their positions, so different choices of leaves give different ordered trees, $\binom{2^{k-1}}{n-2^{k-1}}$ in all. For $n=1$ the one-vertex tree is the only ordered tree. For $n=1,\ldots,8$ the counts are $1,1,2,1,4,6,4,1$. They differ from the [number of binary tree shapes with minimal Sackin index](number-of-sackin-minimal-trees.md): for $n=5$ there are four ordered trees but one shape.

## Sources

- M. Fischer, [“Extremal values of the Sackin tree balance index”](https://doi.org/10.1007/s00026-021-00539-2), *Annals of Combinatorics* 25 (2021), 515–541: Section 2 (ordered trees, p. 519); Section 4.3, Theorem 7 and Remark 11 (p. 537). The statements and their numbering are the same in [arXiv:1801.10418v6](https://arxiv.org/abs/1801.10418v6).
