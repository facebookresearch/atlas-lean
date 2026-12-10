# Near-cubic algorithm for binary explaining trees

This page concerns the running time needed to decide whether a properly colored digraph on a gene set is explained by a binary gene tree, and to build such a tree when one exists.

Let $(\vec G,\sigma)$ be a properly vertex-colored digraph on the gene set $L$, with colors denoting species, and let $|L|$ be the number of genes. A leaf-colored tree $(T,\sigma)$ on $L$ *explains* it if $(x,y)$ is an arc iff $\sigma(x)\ne\sigma(y)$ and $y$ is a closest relative of $x$ in $T$ (minimal last common ancestor) among the genes of color $\sigma(y)$. A *binary explaining tree* is a binary (fully resolved) tree that explains $(\vec G,\sigma)$.

**Theorem.** For a properly colored digraph $(\vec G,\sigma)$ on $L$, a binary explaining tree can be constructed, or its nonexistence certified, in $O(|L|^3\log^2|L|)$ time.

## Sources

- David Schaller, Manuela Geiß, Marc Hellmuth and Peter F. Stadler, "Best Match Graphs with Binary Trees", arXiv:2011.00511 (2020), Corollary 1, <https://doi.org/10.48550/arXiv.2011.00511>.
