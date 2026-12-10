# Top-down BMG editing outputs the BMG of its tree

A top-down heuristic for BMG editing recursively partitions the gene set and applies the edits that each partition forces. This page answers what graph the heuristic outputs and whether that graph is always a best match graph.

**Setting.** Let $(\vec G=(V,E),\sigma)$ be a properly vertex-colored digraph (genes colored by species). For a leaf-colored tree $T$ on $V$ let $\vec G(T,\sigma)$ be its best match graph (BMG): $(x,y)$ is an arc iff $\sigma(x)\ne\sigma(y)$ and $y$ is a closest relative of $x$ among genes of color $\sigma(y)$. For a partition $\mathscr{V}=\{V_1,\dots,V_k\}$ of a vertex set, $k\ge2$, let $\mathscr{T}(\mathscr{V})$ be the trees whose root's children have leaf sets exactly $V_1,\dots,V_k$. The **unsatisfiable relations** $U(\vec G,\mathscr{V})$ are the ordered pairs $(x,y)$ that must be edited for every $T\in\mathscr{T}(\mathscr{V})$ (arcs absent from every $\vec G(T,\sigma)$, or non-arcs present in every one).

*Top-down editing.* Start with the current graph $\vec G^*=\vec G$ and the current vertex set $V'=V$. Recursively choose a partition $\mathscr{V}$ of the current vertex set $V'$ (when $|V'|\ge2$, with at least two parts), apply the edits $U(\vec G^*[V'],\mathscr{V})$, and recurse into each part. Here $\vec G^*[V']$ is the subgraph of the current graph induced on $V'$, and applying the edits inserts each listed non-arc and deletes each listed arc. The tree $T$ built from the partitions has one vertex for each recursion step on $V'$ (a leaf when $|V'|=1$), whose children are the vertices of the steps on the parts of the partition chosen for $V'$.

**Theorem.** The output graph equals $\vec G(T,\sigma)$ for the tree $T$ built from the partitions, so it is a BMG.

## Sources

- David Schaller, Manuela Geiß, Marc Hellmuth and Peter F. Stadler, "Heuristic Algorithms for Best Match Graph Editing", arXiv:2103.07280 (2021), Theorem 1 (Section 5), <https://doi.org/10.48550/arXiv.2103.07280>.
