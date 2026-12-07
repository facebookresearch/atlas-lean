# Edits forced by every tree in BMG editing

Which arc insertions and deletions must every BMG editing of a properly colored gene digraph make, whatever phylogenetic tree on the genes is chosen to explain the edited graph?

**Setting.** Let $(\vec G=(V,E),\sigma)$ be a properly vertex-colored digraph (genes colored by species). For a leaf-colored tree $T$ on $V$ let $\vec G(T,\sigma)$ be its best match graph (BMG): $(x,y)$ is an arc iff $\sigma(x)\ne\sigma(y)$ and $y$ is a closest relative of $x$ among genes of color $\sigma(y)$. A tree is phylogenetic if every inner vertex has at least two children. An ordered pair $(x,y)$ must be edited for a tree $T$ if it is an arc of $\vec G$ but not of $\vec G(T,\sigma)$, or an arc of $\vec G(T,\sigma)$ but not of $\vec G$. For a color $s$, $V[s]$ is the set of genes in $V$ of color $s$.

**Theorem.** For $|V|\ge2$, the pairs that must be edited for every phylogenetic tree on $V$ are exactly $U^*(\vec G)=\{(x,y)\notin E:\ x\ne y,\ V[\sigma(y)]=\{y\}\}$: missing arcs into a gene that is the only one of its species.

## Expansion

Since every tree has some root partition, intersecting over all partitions leaves only the edits that no tree can avoid.

## Sources

- David Schaller, Manuela Geiß, Marc Hellmuth and Peter F. Stadler, "Heuristic Algorithms for Best Match Graph Editing", arXiv:2103.07280 (2021), Theorem 2 (Section 5), <https://doi.org/10.48550/arXiv.2103.07280>.
