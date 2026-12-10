# Additive UR-cost of top-down BMG editing

How many arc edits does the top-down heuristic for BMG editing make in total, and how does this count relate to the costs of the partitions that it chooses at its recursion steps?

**Setting.** Let $(\vec G=(V,E),\sigma)$ be a properly vertex-colored digraph (genes colored by species). For a leaf-colored tree $T$ on $V$ let $\vec G(T,\sigma)$ be its best match graph (BMG): $(x,y)$ is an arc iff $\sigma(x)\ne\sigma(y)$ and $y$ is a closest relative of $x$ among genes of color $\sigma(y)$. For a partition $\mathscr{V}=\{V_1,\dots,V_k\}$ of a vertex set, $k\ge2$, let $\mathscr{T}(\mathscr{V})$ be the trees whose root's children have leaf sets exactly $V_1,\dots,V_k$. The **unsatisfiable relations** $U(\vec G,\mathscr{V})$ are the ordered pairs $(x,y)$ that must be edited for every $T\in\mathscr{T}(\mathscr{V})$ (arcs absent from every $\vec G(T,\sigma)$, or non-arcs present in every one), and $c(\vec G,\mathscr{V})=|U(\vec G,\mathscr{V})|$ is the **UR-cost** of the partition.

*Top-down editing.* Start with the current graph $\vec G^*=\vec G$ and the current vertex set $V'=V$. Recursively choose a partition $\mathscr{V}$ of the current vertex set $V'$ (when $|V'|\ge2$, with at least two parts), apply the edits $U(\vec G^*[V'],\mathscr{V})$, and recurse into each part. Here $\vec G^*[V']$ is the subgraph of the current graph induced on $V'$, and applying the edits inserts each listed non-arc and deletes each listed arc. The edit cost is the total number of arc insertions and deletions that separate the output graph from $\vec G$.

**Lemma.** In top-down editing, with $c(\vec G^*[V'],\mathscr{V})$ the UR-cost of the partition chosen in the step on $V'$, its edit cost is the sum of the UR-costs of the chosen partitions (edit sets of different steps are disjoint).

## Sources

- David Schaller, Manuela Geiß, Marc Hellmuth and Peter F. Stadler, "Heuristic Algorithms for Best Match Graph Editing", arXiv:2103.07280 (2021), Lemma lem:independent-U and Corollary 1 (Section 5), <https://doi.org/10.48550/arXiv.2103.07280>.
