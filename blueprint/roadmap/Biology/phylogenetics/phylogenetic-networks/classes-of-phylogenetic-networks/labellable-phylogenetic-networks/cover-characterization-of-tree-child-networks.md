# Cover characterization of tree-child networks

This page asks which expanding covers come from tree-child networks, the labellable phylogenetic networks in which every non-leaf vertex has a child that is not a reticulation.

**Setting.** A rooted phylogenetic network on leaves $[n]=\{1,\dots,n\}$ is *labellable* if no two non-leaf vertices have the same set of children; order finite sets of integers by $A \prec B$ if $A \subset B$ or $\min(A\setminus B) < \min(B\setminus A)$, and label the non-root non-leaf vertices by $n+1,\dots,m$ in turn, the $i$-th label going to the vertex whose children set is $\prec$-minimal among the unlabelled vertices all of whose children are already labelled. This turns the network into its *cover* $\mathcal C$, the collection of children-label sets of all non-leaf vertices, the root included, a family of subsets of $[m]=\{1,\dots,m\}$ whose union is $[m]$; $|\mathcal C|$ denotes its number of sets. Labellable networks are in bijection with *expanding covers*: covers of $[m]$ in which, with $n=m-|\mathcal C|+1$, no element of $[n]$ appears twice and, for each $i=1,\dots,|\mathcal C|$, at least $i$ sets lie in $[n+i-1]$. The *network* of an expanding cover $\mathcal C$ is the labellable network whose cover is $\mathcal C$. An integer appearing in two or more sets is a reticulation (a vertex with several parents), called a *repeated* integer; an integer appearing in exactly one set is *once-appearing* and labels a tree vertex, a vertex with one parent, that is, a non-reticulate vertex.

**Theorem.** Let $\mathcal C$ be an expanding cover and $N$ its network. Then $N$ is tree-child (every non-leaf vertex has a non-reticulate child) iff each set of $\mathcal C$ contains an integer appearing exactly once in $\mathcal C$; equivalently, every set containing a repeated integer also contains a once-appearing integer.

## Expansion

Each set of the cover is the children of one vertex, and an integer occurring in several sets is a vertex with several parents. A set containing an integer that appears only once is a vertex with a tree child, giving the tree-child condition.

## Sources

- Andrew Francis, Daniele Marchei and Mike Steel, "Phylogenetic network classes through the lens of expanding covers", Journal of Mathematical Biology 88 (2024), 58, <https://doi.org/10.1007/s00285-024-02075-y>; numbering as in arXiv:2306.06519: Theorem 4.1 (equivalent form: Theorem 6.3).
