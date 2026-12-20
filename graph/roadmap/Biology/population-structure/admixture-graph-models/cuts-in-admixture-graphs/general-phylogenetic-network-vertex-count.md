# Vertex count and finiteness of general phylogenetic networks

Let $\ell \ge 1$ and $k \ge 0$. Every [rooted binary phylogenetic network](../../../coalescent-theory/level-1-network-identifiability/rooted-binary-network.md) (multiple edges allowed) with $\ell$ leaves and $k$ reticulation vertices has

$$n = 2\ell + 2k - 1$$

vertices, that is, $\ell + k = (n + 1)/2$; in particular $n$ is odd.

For fixed $k$, there are finitely many such networks with $\ell$ labelled leaves for each $\ell$, counted up to isomorphism preserving the leaf labels and the edge multiplicities, and finitely many with $n$ labelled vertices for each $n$; their numbers are the [leaf-labelled count](../../../phylogenetics/phylogenetic-networks/enumeration-of-level-k-phylogenetic-networks/random-trees-and-phylogenetic-networks/enumeration-of-general-phylogenetic-networks/leaf-count.md) $\tilde G_{k,\ell}$ and the [vertex-labelled count](../../../phylogenetics/phylogenetic-networks/enumeration-of-level-k-phylogenetic-networks/random-trees-and-phylogenetic-networks/enumeration-of-general-phylogenetic-networks/vertex-count.md) $G_{k,n}$.

## Depends on

- [Rooted Binary Network](../../../coalescent-theory/level-1-network-identifiability/rooted-binary-network.md)
- [Leaf Count](../../../phylogenetics/phylogenetic-networks/enumeration-of-level-k-phylogenetic-networks/random-trees-and-phylogenetic-networks/enumeration-of-general-phylogenetic-networks/leaf-count.md)
- [Vertex Count](../../../phylogenetics/phylogenetic-networks/enumeration-of-level-k-phylogenetic-networks/random-trees-and-phylogenetic-networks/enumeration-of-general-phylogenetic-networks/vertex-count.md)

## Proof depends on

None.

## Sources

- M. Mansouri, *Counting general phylogenetic networks*, Australasian Journal of Combinatorics 83(1) (2022), 40–86, <https://ajc.maths.uq.edu.au/v83.p040>: §2.1, p. 43 (each class of networks considered, with size the number of vertices or the number of leaves, has finitely many objects of each size), §4.0.2, p. 52 (the relation $\ell + k = (n + 1)/2$ with $n$ always odd, which the source recalls from C. McDiarmid, C. Semple and D. Welsh, *Counting phylogenetic networks*, Annals of Combinatorics 19(1) (2015), 205–224 (not read; unverified)).
