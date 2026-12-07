# Consistency of top-down BMG editing

A BMG editing heuristic is consistent when it leaves every graph that already is a best match graph unchanged. This page asks which partition choices at the recursion steps make the top-down editing heuristic consistent.

**Setting.** Let $(\vec G=(V,E),\sigma)$ be a properly vertex-colored digraph (genes colored by species). For a leaf-colored tree $T$ on $V$ let $\vec G(T,\sigma)$ be its best match graph (BMG): $(x,y)$ is an arc iff $\sigma(x)\ne\sigma(y)$ and $y$ is a closest relative of $x$ among genes of color $\sigma(y)$. For a partition $\mathscr{V}=\{V_1,\dots,V_k\}$ of a vertex set, $k\ge2$, let $\mathscr{T}(\mathscr{V})$ be the trees whose root's children have leaf sets exactly $V_1,\dots,V_k$. The **unsatisfiable relations** $U(\vec G,\mathscr{V})$ are the ordered pairs $(x,y)$ that must be edited for every $T\in\mathscr{T}(\mathscr{V})$ (arcs absent from every $\vec G(T,\sigma)$, or non-arcs present in every one), and $c(\vec G,\mathscr{V})=|U(\vec G,\mathscr{V})|$ is the **UR-cost** of the partition.

*Top-down editing.* Start with the current graph $\vec G^*=\vec G$ and the current vertex set $V'=V$. Recursively choose a partition $\mathscr{V}$ of the current vertex set $V'$ (when $|V'|\ge2$, with at least two parts), apply the edits $U(\vec G^*[V'],\mathscr{V})$, and recurse into each part. Here $\vec G^*[V']$ is the subgraph of the current graph induced on $V'$, and applying the edits inserts each listed non-arc and deletes each listed arc.

*Partition rules.* At a step on $V'$ with $|V'|\ge2$, a partition of minimal UR-cost has the least $c(\vec G^*[V'],\mathscr{V})$ among all partitions of $V'$ with at least two parts. The informative triples $\mathscr{R}(\vec G^*[V'],\sigma_{|V'})$ are the triples $xy|y'$ of distinct genes in $V'$ with $\sigma(x)\ne\sigma(y)=\sigma(y')$ such that $(x,y)$ is an arc and $(x,y')$ is not an arc of $\vec G^*[V']$. Their Aho graph $[\mathscr{R}(\vec G^*[V'],\sigma_{|V'}),V']$ is the undirected graph on $V'$ with an edge $xy$ iff $xy|z$ is an informative triple for some $z\in V'$. Its component partition is the set of its connected components.

**Theorem.** The algorithm leaves every BMG unchanged if at each step it picks either a partition of minimal UR-cost, or, when the Aho graph of the informative triples is disconnected with zero-cost component partition, that component partition.

## Expansion

Practical variants choose the partition heuristically; in the benchmarks, community-detection partitioning performed best.

## Sources

- David Schaller, Manuela Geiß, Marc Hellmuth and Peter F. Stadler, "Heuristic Algorithms for Best Match Graph Editing", arXiv:2103.07280 (2021), Theorem 3 (Section 5), <https://doi.org/10.48550/arXiv.2103.07280>.
