# Rooted species tree determined by its triplets

This page is about recovering the topology of a rooted species tree on $n$ taxa from the rooted triplets that it shows on its subsets of three taxa. The question is whether these triplets fix the tree.

**Setting.** Let $S$ be a rooted binary species tree on a leaf set of $n$ taxa. For a subset of three taxa, the triplet of $S$ on that subset is the rooted tree on those three taxa that $S$ displays: keep only the paths in $S$ between these taxa and the root, and suppress the vertices of degree two. It is one of the three rooted triplets, and it is named by the pair of taxa that forms its cherry. The compatible rooted triples of $S$ are these $\binom{n}{3}$ triplets, one for each subset of three taxa. The tree is determined by its triplets when every rooted binary tree on the same $n$ taxa with the same triplets on every subset of three taxa has the same rooted topology as $S$.

**Theorem.** Let $S$ be a rooted binary species tree on $n$ taxa. Then the $n$-taxon rooted species tree $S$ is determined by its triplets (a rooted tree is recovered from its compatible rooted triples).

## Depends on

- [Rooted binary species tree with branch lengths](../../../coalescent-theory/multispecies-coalescent/species-tree.md)

## Proof depends on

- [A rooted binary tree is determined by its triplets](../splits-compatibility-ultrametrics-and-upgma/eq-of-displays-triplet-iff.md)

## Sources

- Andrew Richards and Laura Kubatko, "Bayesian Weighted Triplet and Quartet Methods for Species Tree Inference", arXiv (2020), Section 3, paragraph following Theorem 3.1 (citing Proposition 4 of Steel 1993), <https://doi.org/10.48550/arXiv.2010.06063>.
