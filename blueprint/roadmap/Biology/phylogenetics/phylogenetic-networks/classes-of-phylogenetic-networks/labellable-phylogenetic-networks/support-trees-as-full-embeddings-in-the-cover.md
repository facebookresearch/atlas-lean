# Support trees as full embeddings in the cover

This page relates the support trees of a tree-based labellable network to the ways a partition can be fitted, block by block, inside the sets of the network's cover.

**Setting.** A rooted phylogenetic network on leaves $[n]=\{1,\dots,n\}$ is *labellable* if no two non-leaf vertices have the same set of children; order finite sets of integers by $A \prec B$ if $A \subset B$ or $\min(A\setminus B) < \min(B\setminus A)$, and label the non-root non-leaf vertices by $n+1,\dots,m$ in turn, the $i$-th label going to the vertex whose children set is $\prec$-minimal among the unlabelled vertices all of whose children are already labelled. This turns the network into its *cover* $\mathcal C$, the collection of children-label sets of all non-leaf vertices, the root included, a family of subsets of $[m]=\{1,\dots,m\}$ whose union is $[m]$; $|\mathcal C|$ denotes its number of sets. Labellable networks are in bijection with *expanding covers*: covers of $[m]$ in which, with $n=m-|\mathcal C|+1$, no element of $[n]$ appears twice and, for each $i=1,\dots,|\mathcal C|$, at least $i$ sets lie in $[n+i-1]$. The *network* of an expanding cover $\mathcal C$ is the labellable network whose cover is $\mathcal C$. An integer appearing in two or more sets is a reticulation. A *partition* $\pi$ of $[m]$ is a family of non-empty, pairwise disjoint subsets of $[m]$ (its blocks) whose union is $[m]$, and $|\pi|$ is its number of blocks. A partition $\pi$ of $[m]$ *embeds* in $\mathcal C$ if some injective map sends each block $A\in\pi$ to a set $A'\in\mathcal C$ with $A\subseteq A'$, and *fully embeds* if moreover $|\pi|=|\mathcal C|$. A *full embedding* is a partition $\pi$ of $[m]$ together with such an injective map witnessing that $\pi$ fully embeds in $\mathcal C$; one partition may fully embed in several ways. A network is *tree-based* if it is obtained from a spanning tree with the same leaves by adding arcs, and a *support tree* of it is a spanning tree of it whose leaves are the leaves of the network.

**Theorem.** Let $\mathcal C$ be an expanding cover and $N$ its network, and let $N$ be tree-based. Then full embeddings are in bijection with support trees of $N$.

## Expansion

Each set of the cover is the children of one vertex, and an integer occurring in several sets is a vertex with several parents. Choosing for every reticulation one of its occurrences (deleting the others) yields a partition embedded in the cover, and this partition has as many blocks as the cover exactly when every parent keeps at least one child, which is the condition that the chosen arcs form a spanning tree with the original leaves, i.e. a support tree.

## Sources

- Andrew Francis, Daniele Marchei and Mike Steel, "Phylogenetic network classes through the lens of expanding covers", Journal of Mathematical Biology 88 (2024), 58, <https://doi.org/10.1007/s00285-024-02075-y>; numbering as in arXiv:2306.06519: Corollary 3.3.
