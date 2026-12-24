# Displayed topology selected by zero-one inheritance

Let $N$ be a finite rooted binary phylogenetic network with leaves labelled bijectively by a
nonempty taxon set $X$. The root has two children, each other internal tree node has one parent
and two children, each leaf has one parent, and each reticulation has two distinct parents and
one child. Suppose every inheritance probability is $0$ or $1$.

The **selected displayed topology** is the rooted tree topology on $X$ obtained as follows:

1. At each reticulation keep the incoming edge of probability $1$ and delete the other. Keep all
   tree edges. This gives the [active graph](../../../population-structure/admixture-graph-models/admixture-graphs/active-graph.md).
2. Repeatedly remove any unlabelled leaf and its incoming edge. Suppress each vertex with one
   parent and one child by joining the parent directly to the child. If the root has just one
   child, replace it by that child until the root branches or is itself a labelled leaf.

The topology is taken up to rooted isomorphism preserving the leaf labels, with no order on
children. The [zero-one reduction](zero-one-displayed-tree-law.md) specifies the lengths of the
paths represented by its edges.

## Depends on

- [Phylogenetic network (routing skeleton)](../../../population-structure/admixture-graph-models/admixture-graphs/phylo-network.md)
- [Inheritance probability of a parent](../../../population-structure/admixture-graph-models/admixture-graphs/inherit.md)
- [Active graph of a phylogenetic network](../../../population-structure/admixture-graph-models/admixture-graphs/active-graph.md)

## Proof depends on

- [With zero-one inheritance the active graph is a rooted tree](../../../population-structure/admixture-graph-models/admixture-graphs/is-rooted-tree-active-graph.md)

## Sources

- S. Lutteropp, C. Scornavacca, A. M. Kozlov, B. Morel and A. Stamatakis, *NetRAX: accurate and fast maximum likelihood phylogenetic network inference*, Bioinformatics 38 (2022), [PMC9344847.1](https://pmc.ncbi.nlm.nih.gov/articles/PMC9344847/), §2.1, first paragraph and the construction following Figure 1 (parent selection and removal of unlabelled leaves and single-child paths, not a coalescent law) (not read; unverified).
- [The active graph for zero-one inheritance](../../../population-structure/admixture-graph-models/admixture-graphs/is-rooted-tree-active-graph.md), for the unique positive incoming edge at each non-root node.
