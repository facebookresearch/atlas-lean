# Reticulations of a galled network are cut nodes

This page is about the structure of galled networks, which are rooted phylogenetic networks where every pair of reticulate edges into a reticulation closes a tree cycle. It asks how a reticulation sits between the part of the network below it and the rest of the network.

**Setting.** Let $\mathcal X$ be a finite set of taxa. A rooted phylogenetic network $N$ on $\mathcal X$ is a connected rooted DAG with a single node of in-degree 0 (the root). Its leaves, the nodes of out-degree 0, are labelled bijectively by $\mathcal X$. In $N$, nodes of in-degree at most one are *tree nodes*, and others are *reticulations*. Edges into reticulations are *reticulate edges*, and all others are *tree edges*. $N$ is a *galled network* if for every reticulation $r$ and every pair of reticulate edges $p, q$ into $r$ there is a *tree cycle*: an undirected cycle through $p$ then $q$ that otherwise uses only tree edges. The *descendants* of a node $r$ are the nodes reached from $r$ by a directed path of at least one edge. A node $r$ is a *cut node separating* a set $A$ of nodes from a set $B$ of nodes if every undirected path in $N$ from a node of $A$ to a node of $B$ passes through $r$.

**Lemma.** Every reticulation $r$ of a galled network is a cut node separating the descendants of $r$ from the other nodes.

## Expansion

The cut-node property follows from the tree cycles: removing $r$ leaves its descendants attached only through $r$, because every alternative route would need a reticulate edge outside the tree cycle.

## Sources

- D. H. Huson, R. Rupp, V. Berry, P. Gambette, C. Paul, "Computing galled networks from real data", Bioinformatics (2009), Section 2, remark after Definition 1 (credited there to Huson and Kloepper, 2007). <https://doi.org/10.1093/bioinformatics/btp217> (PMC2687971).
