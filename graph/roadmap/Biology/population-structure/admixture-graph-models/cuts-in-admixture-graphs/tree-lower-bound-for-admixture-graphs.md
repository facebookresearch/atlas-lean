# Tree lower bound for admixture graphs

Let $X$ be a finite set of $n\ge 1$ labels and let $k\ge 0$ be an integer. Write $\mathcal A_k(X)$ for the isomorphism classes of rooted binary phylogenetic networks on $X$ with exactly $k$ hybrid vertices. The root has outdegree two. Parallel edges are allowed, and isomorphisms preserve leaf labels and edge multiplicities. With no further restriction on the networks, the leaf-labelled count is $\tilde G_{k,n}=|\mathcal A_k(X)|$.

If $n+k\ge 2$, there is an injection from rooted binary phylogenetic trees on $X$ with unordered children into $\mathcal A_k(X)$. In particular,

$$\tilde G_{k,n}\ge (2n-3)!!.$$

Subtraction is truncated at zero. For $n=1$ the source consists of the single labelled vertex, the bound is $0!!=1$ and the hypothesis requires $k\ge 1$.

## Depends on

- [Rooted Binary Network](../../../coalescent-theory/level-1-network-identifiability/rooted-binary-network.md)
- [Leaf Count](../../../phylogenetics/phylogenetic-networks/enumeration-of-level-k-phylogenetic-networks/random-trees-and-phylogenetic-networks/enumeration-of-general-phylogenetic-networks/leaf-count.md)
- [Rooted binary phylogenetic tree](../../../../Combinatorics/elementary-enumeration/counting-binary-phylogenetic-trees/rooted-binary-tree.md)
- [Multiplying by every second integer](../../../../Combinatorics/elementary-enumeration/double-factorials/multiplying-by-every-second-integer.md)

## Proof depends on

- [Vertex count and finiteness of general phylogenetic networks](general-phylogenetic-network-vertex-count.md)
- [Schröder's count of rooted binary phylogenetic trees](../../../../Combinatorics/elementary-enumeration/counting-binary-phylogenetic-trees/nat-card-rooted-binary-tree.md)
- [Natural cardinality under an injection](../../../../SetTheory/finite-sets/cardinality-of-finite-sets/natural-cardinality-under-an-injection.md)

## Expansion

- A map on label-preserving isomorphism classes with exactly the prescribed number of hybrid vertices, including the single-label case.
- Recovery of the input tree up to label-preserving isomorphism.
- The cardinality comparison for every admissible pair $(n,k)$.

## Background

- [Leaf-labelled general networks with one reticulation vertex](leaf-labelled-general-networks-with-one-reticulation.md): the case $k=1$.
- [Asymptotic count of general phylogenetic networks with few reticulations](../../../phylogenetics/phylogenetic-networks/enumeration-of-level-k-phylogenetic-networks/random-trees-and-phylogenetic-networks/enumeration-of-general-phylogenetic-networks/asymptotic-count-of-general-networks-with-k-reticulations.md): the regime of fixed $k\ge 1$ and growing $n$.

## Sources

- The injection and bound are derived here for the stated multigraph convention.
- M. Mansouri, *Counting general phylogenetic networks*, Australasian Journal of Combinatorics 83(1) (2022), pp. 40–86, §§2.1 and 4.0.2 (not read; unverified). Background on network enumeration only.
