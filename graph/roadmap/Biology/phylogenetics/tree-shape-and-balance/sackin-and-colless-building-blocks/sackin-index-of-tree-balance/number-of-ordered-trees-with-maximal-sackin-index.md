# Number of ordered trees with maximal Sackin index

An *ordered tree* is a [rooted tree](sackin-index.md) in which the children of each inner vertex carry a left-to-right order; two ordered trees are the same when a root-preserving isomorphism also preserves these orders. An ordered tree is binary when its underlying rooted tree is, and its Sackin index is that of its underlying rooted tree. For $n\ge2$, the number of ordered trees with $n$ leaves whose Sackin index is maximal among all ordered trees with $n$ leaves, binary or not, is $2^{n-2}$.

## Depends on

- [Sackin index of a rooted tree](sackin-index.md), for rooted trees and the Sackin index.

## Proof depends on

- [The caterpillar uniquely maximizes the Sackin index](caterpillar-uniquely-maximizes-the-sackin-index.md), so every maximizer has the caterpillar as its underlying tree.

## Expansion

The maximizers are the orderings of the caterpillar with $n$ leaves. Each of its $n-2$ inner vertices other than the parent of the cherry has one leaf child and one other child, and either may come first; swapping the two leaves of the cherry gives the same ordered tree. So there are $2^{n-2}$ maximizers. They are binary, so the same number counts the maximizers among ordered binary trees. For $n=1$ there is one ordered tree.

## Sources

- M. Fischer, [“Extremal values of the Sackin tree balance index”](https://doi.org/10.1007/s00026-021-00539-2), *Annals of Combinatorics* 25 (2021), 515–541: Section 2 (ordered trees, p. 519); Section 4.3, Corollary 5 (p. 536) and Remark 10 (p. 537). The statements and their numbering are the same in [arXiv:1801.10418v6](https://arxiv.org/abs/1801.10418v6).
