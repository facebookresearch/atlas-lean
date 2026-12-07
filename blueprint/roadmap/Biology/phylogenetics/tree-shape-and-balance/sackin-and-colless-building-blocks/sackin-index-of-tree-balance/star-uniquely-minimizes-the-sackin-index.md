# The star uniquely minimizes the Sackin index

For $n\ge2$, the *star* $T^{star}_n$ is the rooted tree whose $n$ leaves are all children of the root. For every $n\ge2$, the star is the only [rooted tree](sackin-index.md) with $n$ leaves whose Sackin index is minimal among all rooted trees with $n$ leaves, and its Sackin index is

$$
\mathcal S(T^{star}_n)=n .
$$

## Depends on

- [Sackin index of a rooted tree](sackin-index.md), for rooted trees and the Sackin index.

## Proof depends on

None.

## Expansion

In a rooted tree with $n\ge2$ leaves every leaf has depth at least $1$, so the Sackin index is at least $n$, with equality exactly when every leaf is a child of the root. The root then has no other children, since any other child would be an inner vertex with leaves below it at depth at least $2$; so the minimizer is the star. Among binary trees with $n\ge3$ leaves the minimizers are different: their [leaf depths](leaf-depths-of-binary-trees-with-minimal-sackin-index.md) are $k-1$ and $k$ with $k=\lceil\log_2 n\rceil$.

## Sources

- M. Fischer, [“Extremal values of the Sackin tree balance index”](https://doi.org/10.1007/s00026-021-00539-2), *Annals of Combinatorics* 25 (2021), 515–541: Section 2 (p. 520), for the star; Section 4.1, Theorem 5 (p. 532), for the minimizer and its value. The statements and their numbering are the same in [arXiv:1801.10418v6](https://arxiv.org/abs/1801.10418v6).
