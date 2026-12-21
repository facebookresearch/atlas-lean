# Leaf-labelled general networks with one reticulation vertex

For every $\ell \ge 1$, the [number of leaf-labelled general networks](../../../phylogenetics/phylogenetic-networks/enumeration-of-level-k-phylogenetic-networks/random-trees-and-phylogenetic-networks/enumeration-of-general-phylogenetic-networks/leaf-count.md) with $\ell$ leaves and one reticulation vertex, that is, of [rooted binary phylogenetic networks](../../../coalescent-theory/level-1-network-identifiability/rooted-binary-network.md) with leaves labelled $1, \dots, \ell$, one reticulation vertex and multiple edges allowed, counted up to isomorphism preserving the leaf labels and the edge multiplicities, is

$$\tilde G_{1,\ell} = \ell! \cdot 2^{\ell}\left(\frac{(\ell+1)\binom{2\ell}{\ell}}{4^{\ell}} - \frac{1}{2}\right).$$

## Depends on

- [Rooted Binary Network](../../../coalescent-theory/level-1-network-identifiability/rooted-binary-network.md)
- [Leaf Count](../../../phylogenetics/phylogenetic-networks/enumeration-of-level-k-phylogenetic-networks/random-trees-and-phylogenetic-networks/enumeration-of-general-phylogenetic-networks/leaf-count.md)

## Proof depends on

- [Vertex count and finiteness of general phylogenetic networks](general-phylogenetic-network-vertex-count.md)
- [Vertex-labelled general networks with one reticulation vertex](vertex-labelled-general-networks-with-one-reticulation.md)

## Remarks

The source's claims beyond the statement above. A general network with one reticulation vertex and no multiple edges is a tree-child network (§4.0.3, p. 53); the page [Leaf-labelled tree-child networks with one reticulation](../../../phylogenetics/phylogenetic-networks/few-reticulation-network-counts/leaf-labelled-tree-child-count-one.md) states their number.

## Sources

- M. Mansouri, *Counting general phylogenetic networks*, Australasian Journal of Combinatorics 83(1) (2022), 40–86, <https://ajc.maths.uq.edu.au/v83.p040>: §4.0.2, the relation $\tilde G_{1,\ell} = \frac{\ell!}{n!} G_{1,n}$ with $n = 2\ell + 1$ and Eq. (7), p. 53; §4.0.3, p. 53 (networks with one reticulation vertex and no multiple edges are tree-child).
