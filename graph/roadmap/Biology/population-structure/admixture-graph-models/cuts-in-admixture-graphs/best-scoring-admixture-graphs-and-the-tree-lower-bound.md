# Best-scoring admixture graphs and the tree lower bound

This node covers the size of the search space for admixture graphs on a fixed set of populations.

Let $X$ be a finite set of $n \ge 1$ populations and $k \ge 0$ an integer. An admixture graph with $k$ admixture events on $X$ is taken here to be a [rooted binary phylogenetic network](../../../coalescent-theory/level-1-network-identifiability/rooted-binary-network.md) on $X$ with $k$ hybrid vertices (the admixture vertices), up to isomorphism preserving the leaf labels and the edge multiplicities; parallel edges are allowed. Such a graph has $2n + 2k - 1$ vertices by the [vertex count](general-phylogenetic-network-vertex-count.md). It has $n + k - 2$ tree vertices, none exists for $n = 1$ and $k = 0$, and for fixed $X$ and $k$ there are finitely many, namely the [leaf-labelled count](../../../phylogenetics/phylogenetic-networks/enumeration-of-level-k-phylogenetic-networks/random-trees-and-phylogenetic-networks/enumeration-of-general-phylogenetic-networks/leaf-count.md) $\tilde G_{k,n}$; this number is given [exactly for $k = 1$](leaf-labelled-general-networks-with-one-reticulation.md) and [asymptotically for fixed $k \ge 1$](../../../phylogenetics/phylogenetic-networks/enumeration-of-level-k-phylogenetic-networks/random-trees-and-phylogenetic-networks/enumeration-of-general-phylogenetic-networks/asymptotic-count-of-general-networks-with-k-reticulations.md).

The target states two consequences. First, when $n + k \ge 2$, for any real-valued score on these graphs (for example a fit statistic computed from $f$-statistics) a best-scoring graph exists: a maximizer of the score over this finite nonempty set. The computational complexity of finding it is a separate question. Second, for $n + k \ge 2$, admixture graphs with $k$ admixture events on $X$ are at least as numerous as [rooted binary phylogenetic trees](../../../../Combinatorics/elementary-enumeration/counting-binary-phylogenetic-trees/rooted-binary-tree.md) on $X$, which number $(2n-3)!!$ by [Schröder's count](../../../../Combinatorics/elementary-enumeration/counting-binary-phylogenetic-trees/nat-card-rooted-binary-tree.md):

$$\tilde G_{k,n} \ge (2n-3)!!.$$

## Depends on

- [Rooted Binary Network](../../../coalescent-theory/level-1-network-identifiability/rooted-binary-network.md)
- [Leaf Count](../../../phylogenetics/phylogenetic-networks/enumeration-of-level-k-phylogenetic-networks/random-trees-and-phylogenetic-networks/enumeration-of-general-phylogenetic-networks/leaf-count.md)
- [Vertex count and finiteness of general phylogenetic networks](general-phylogenetic-network-vertex-count.md)
- [Rooted binary phylogenetic tree](../../../../Combinatorics/elementary-enumeration/counting-binary-phylogenetic-trees/rooted-binary-tree.md)
- [Schröder's count of rooted binary phylogenetic trees](../../../../Combinatorics/elementary-enumeration/counting-binary-phylogenetic-trees/nat-card-rooted-binary-tree.md)

## Proof depends on

- [Leaf-labelled general networks with one reticulation vertex](leaf-labelled-general-networks-with-one-reticulation.md)
- [Asymptotic count of general phylogenetic networks with few reticulations](../../../phylogenetics/phylogenetic-networks/enumeration-of-level-k-phylogenetic-networks/random-trees-and-phylogenetic-networks/enumeration-of-general-phylogenetic-networks/asymptotic-count-of-general-networks-with-k-reticulations.md)

## Expansion

An expansion states separately, each from a source fixing these conventions:

- the tree-vertex count $n + k - 2$ and the emptiness of the set for $n = 1$ and $k = 0$, from the vertex count;
- that the set of admixture graphs with $k$ admixture events on $X$ is nonempty when $n + k \ge 2$, so that a best-scoring graph exists;
- the lower bound by an injection from rooted binary trees on $X$ into admixture graphs with $k$ admixture events, for all $n$ and $k$ with $n + k \ge 2$.

For $k = 1$ the bound compares the [exact count](leaf-labelled-general-networks-with-one-reticulation.md) with $(2n-3)!!$, and for fixed $k \ge 1$ and large $n$ the [asymptotic count](../../../phylogenetics/phylogenetic-networks/enumeration-of-level-k-phylogenetic-networks/random-trees-and-phylogenetic-networks/enumeration-of-general-phylogenetic-networks/asymptotic-count-of-general-networks-with-k-reticulations.md) with the growth of $(2n-3)!!$; both comparisons need a source or their own proof.

Prerequisites:

- [Leaf-labelled general networks with one reticulation vertex](leaf-labelled-general-networks-with-one-reticulation.md)
- [Asymptotic count of general phylogenetic networks with few reticulations](../../../phylogenetics/phylogenetic-networks/enumeration-of-level-k-phylogenetic-networks/random-trees-and-phylogenetic-networks/enumeration-of-general-phylogenetic-networks/asymptotic-count-of-general-networks-with-k-reticulations.md)
- [Schröder's count of rooted binary phylogenetic trees](../../../../Combinatorics/elementary-enumeration/counting-binary-phylogenetic-trees/nat-card-rooted-binary-tree.md)

## Sources

- R. Maier, P. Flegontov, O. Flegontova, U. Işıldak, P. Changmai and D. Reich, *On the limits of fitting complex models of population history to f-statistics*, eLife 12 (2023), e85492, <https://doi.org/10.7554/eLife.85492>, <https://reich.hms.harvard.edu/sites/reich.hms.harvard.edu/files/inline-files/elife-85492-v2.pdf>: Abstract, p. 1 (systematic search over the vast space of admixture graphs), Introduction, p. 2 (exhaustive testing of all graphs for given populations and number of admixture events is limited to small graphs, typically up to six groups and two admixture events, because the number of graphs grows rapidly), p. 14 (all 105 branching orders of a five-population clade tested), p. 42 (in their graphs every lineage ends at a leaf with a single parent).
- M. Mansouri, *Counting general phylogenetic networks*, Australasian Journal of Combinatorics 83(1) (2022), 40–86, <https://ajc.maths.uq.edu.au/v83.p040> (definitions and counts of general phylogenetic networks).
