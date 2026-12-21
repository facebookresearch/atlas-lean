# Vertex-labelled general networks with one reticulation vertex

Let $G_{1,n}$ be the [number of vertex-labelled general networks](../../../phylogenetics/phylogenetic-networks/enumeration-of-level-k-phylogenetic-networks/random-trees-and-phylogenetic-networks/enumeration-of-general-phylogenetic-networks/vertex-count.md) with $n$ vertices and one reticulation vertex: [rooted binary phylogenetic networks](../../../coalescent-theory/level-1-network-identifiability/rooted-binary-network.md), multiple edges allowed, whose $n$ vertices carry distinct labels, two of them being equal when they have the same number of edges from each label to each label. Then $G_{1,n} = 0$ for every even $n$, and for every odd $n \ge 3$

$$G_{1,n} = n! \cdot 2^{(n-3)/2}\left(\frac{(n+1)\binom{n-1}{(n-1)/2}}{2^{n-1}} - 1\right).$$

The case $n = 1$ is not covered by this statement.

## Depends on

- [Rooted Binary Network](../../../coalescent-theory/level-1-network-identifiability/rooted-binary-network.md)
- [Vertex Count](../../../phylogenetics/phylogenetic-networks/enumeration-of-level-k-phylogenetic-networks/random-trees-and-phylogenetic-networks/enumeration-of-general-phylogenetic-networks/vertex-count.md)

## Proof depends on

- [Vertex count and finiteness of general phylogenetic networks](general-phylogenetic-network-vertex-count.md)

## Sources

- M. Mansouri, *Counting general phylogenetic networks*, Australasian Journal of Combinatorics 83(1) (2022), 40–86, <https://ajc.maths.uq.edu.au/v83.p040>: Proposition 4.1, p. 49 (the exponential generating function), Proposition 4.2, p. 51 ($G_{1,n} = 0$ for even $n$), §4.0.1, Eq. (5), p. 51 (the formula for odd $n$).
