# Efficient cluster containment in galled networks

This page is about the cluster containment problem for galled networks. Given a tree edge of a galled network and a cluster, it asks whether that edge represents the cluster in the softwired sense under some switching, and how hard it is to decide this.

**Setting.** Let $\mathcal X$ be a finite set of taxa. A *cluster* is a subset $C \subset \mathcal X$ with $\emptyset \ne C \ne \mathcal X$. A rooted phylogenetic network $N$ on $\mathcal X$ is a connected rooted DAG with a single node of in-degree 0 (the root). Its leaves, the nodes of out-degree 0, are labelled bijectively by $\mathcal X$. In $N$, nodes of in-degree at most one are *tree nodes*, and others are *reticulations*. Edges into reticulations are *reticulate edges*, and all others are *tree edges*. A *switching* chooses one incoming edge at every reticulation. A tree edge $e$ *represents* a cluster $C$ (in the softwired sense) if there is a switching such that the leaves reachable below $e$ under that switching are exactly $C$. $N$ is a *galled network* if for every reticulation $r$ and every pair of reticulate edges $p, q$ into $r$ there is a *tree cycle*: an undirected cycle through $p$ then $q$ that otherwise uses only tree edges.

For a tree edge $e = (v, w)$, a node is *below* $w$ if it is reached from $w$ by a directed path. Let $L_e$ be the taxa reachable from $w$ by tree edges only. Let $R_e$ be the reticulations reachable from $w$ by tree edges followed by one reticulate edge. For a reticulation $r$, let $Y_r$ be the taxa below $r$, and let the *parents* of $r$ be the sources of the edges into $r$.

**Lemma.** Let $e = (v, w)$ be a tree edge of a galled network $N$. Each $Y_r$ with all parents of $r$ below $w$ is forced into every cluster represented by $e$; every other $r \in R_e$ is optional (all of $Y_r$ or none of it). Hence $e$ represents $C$ iff $C$ equals $L_e$ together with the forced sets and the union of $Y_r$ over some subset of the optional reticulations, which is checked in polynomial time.

## Expansion

Because every reticulation of a galled network is a cut node, the subtrees hanging from reticulations are atomic blocks for cluster containment: under any switching, the leaves below a tree edge are $L_e$ plus whole blocks $Y_r$, and a block is forced exactly when every incoming edge of $r$ starts below $w$. For general rooted networks the cluster containment problem is NP-complete, so the galled condition is what buys tractability.

## Sources

- D. H. Huson, R. Rupp, V. Berry, P. Gambette, C. Paul, "Computing galled networks from real data", Bioinformatics (2009), Section 2, Lemma 1 (Cluster containment for galled networks) and its proof. <https://doi.org/10.1093/bioinformatics/btp217> (PMC2687971).
