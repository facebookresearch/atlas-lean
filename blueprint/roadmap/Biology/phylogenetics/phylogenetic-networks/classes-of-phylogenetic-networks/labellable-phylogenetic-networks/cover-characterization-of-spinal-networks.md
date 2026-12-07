# Cover characterization of spinal networks

This page introduces spinal networks, the labellable networks with a path from a leaf to the root through all non-leaf vertices, and asks how to recognize them from their covers.

**Setting.** A rooted phylogenetic network on leaves $[n]=\{1,\dots,n\}$ is *labellable* if no two non-leaf vertices have the same set of children; order finite sets of integers by $A \prec B$ if $A \subset B$ or $\min(A\setminus B) < \min(B\setminus A)$, and label the non-root non-leaf vertices by $n+1,\dots,m$ in turn, the $i$-th label going to the vertex whose children set is $\prec$-minimal among the unlabelled vertices all of whose children are already labelled. This turns the network into its *cover* $\mathcal C$, the collection of children-label sets of all non-leaf vertices, the root included, a family of subsets of $[m]=\{1,\dots,m\}$ whose union is $[m]$; $|\mathcal C|$ denotes its number of sets. Labellable networks are in bijection with *expanding covers*: covers of $[m]$ in which, with $n=m-|\mathcal C|+1$, no element of $[n]$ appears twice and, for each $i=1,\dots,|\mathcal C|$, at least $i$ sets lie in $[n+i-1]$. The *network* of an expanding cover $\mathcal C$ is the labellable network whose cover is $\mathcal C$. A network is *spinal* if it has a spine, a path from a leaf to the root through every non-leaf vertex. Below, $i$ ranges over $1,\dots,|\mathcal C|$.

**Theorem.** Let $\mathcal C$ be an expanding cover and $N$ its network. Then $N$ is spinal iff $\mathcal C$ has exactly $i$ subsets of $[n+i-1]$ for each $i$.

## Sources

- Andrew Francis, Daniele Marchei and Mike Steel, "Phylogenetic network classes through the lens of expanding covers", Journal of Mathematical Biology 88 (2024), 58, <https://doi.org/10.1007/s00285-024-02075-y>; numbering as in arXiv:2306.06519: Theorem 8.1.
