# Every cluster set has a softwired galled network

This page is about existence. Given an arbitrary set of clusters on a finite set of taxa, it asks whether some galled network represents all of these clusters in the softwired sense. It also compares the answer with galled trees and level-$k$ networks.

**Setting.** Let $\mathcal X$ be a finite set of taxa. A *cluster* is a subset $C \subset \mathcal X$ with $\emptyset \ne C \ne \mathcal X$. A rooted phylogenetic network $N$ on $\mathcal X$ is a connected rooted DAG with a single node of in-degree 0 (the root). Its leaves, the nodes of out-degree 0, are labelled bijectively by $\mathcal X$. In $N$, nodes of in-degree at most one are *tree nodes*, and others are *reticulations*. Edges into reticulations are *reticulate edges*, and all others are *tree edges*. A *switching* chooses one incoming edge at every reticulation. $N$ represents a set of clusters $\mathcal C$ *in the softwired sense* if for every $C \in \mathcal C$ there are a tree edge $e$ and a switching such that the leaves reachable below $e$ under that switching are exactly $C$.

$N$ is a *galled network* if for every reticulation $r$ and every pair of reticulate edges $p, q$ into $r$ there is a *tree cycle*: an undirected cycle through $p$ then $q$ that otherwise uses only tree edges. A *biconnected component* of $N$ is a subgraph induced by a maximal set of nodes in which any two nodes are joined by two undirected paths that share no other node. A *galled tree* is a network in which each biconnected component contains at most one reticulation. A *level-$k$ network* is a network in which each biconnected component contains at most $k$ reticulations.

**Theorem.** Every set of clusters on $\mathcal X$ is represented in the softwired sense by some galled network (unlike galled trees or level-$k$ networks).

## Expansion

Existence follows from a construction attaching every leaf except one to a reticulation with two parents, one on each side of a split, which represents any cluster containing or avoiding the first taxon.

## Sources

- D. H. Huson, R. Rupp, V. Berry, P. Gambette, C. Paul, "Computing galled networks from real data", Bioinformatics (2009), Section 2, text before Figure 2 and the construction of Figure 2. <https://doi.org/10.1093/bioinformatics/btp217> (PMC2687971).
