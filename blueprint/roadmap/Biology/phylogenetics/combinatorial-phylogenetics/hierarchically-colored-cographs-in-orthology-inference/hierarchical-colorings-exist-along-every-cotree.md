# Hierarchical colorings exist along every cotree

Not every coloring of a cograph is hierarchical along a given binary cotree, and a cograph usually has many binary cotrees. This page asks whether every cograph, for each of its binary cotrees, has some coloring that is hierarchical along that cotree.

**Definitions.** A (proper vertex) *coloring* of a graph $G=(V,E)$ is a surjective map $\sigma: V\to S$ with $\sigma(x)\neq\sigma(y)$ whenever $xy\in E$. For a vertex set or subgraph $W$, $\sigma(W)$ is the set of colors used on it. A *cograph* is $K_1$, a disjoint union of cographs, or a join of cographs. Equivalently, it has a cotree $(T,t)$: a rooted tree whose leaves are the vertices of $G$ and whose inner nodes are labeled $1$ (join) or $0$ (disjoint union). Each node $u$ induces the subgraph $G(u)$ of $G$ on the leaves below $u$. The cotree is *binary* if every inner node has exactly two children. A vertex coloring $\sigma$ is *hierarchical with respect to a binary cotree* $(T,t)$ if $(G,\sigma)$ is built along $(T,t)$ by the following rules, where $H_1$ and $H_2$ are the subgraphs induced at the two children of a node:
- (K1) a single colored vertex;
- (K2) a join $H_1 \Join H_2$ with $\sigma(V(H_1)) \cap \sigma(V(H_2)) = \emptyset$;
- (K3) a disjoint union $H_1 \,\dot\cup\, H_2$ with $\sigma(V(H_1)) \cap \sigma(V(H_2)) \in \{\sigma(V(H_1)), \sigma(V(H_2))\}$ (one color set contains the other).

**Theorem.** Hierarchical colorings of cographs always exist: every cograph has a hierarchical coloring with respect to each of its binary cotrees.

## Sources

- Dulce I. Valdivia, Manuela Geiß, Maribel Hernández Rosales, Peter F. Stadler and Marc Hellmuth, "Hierarchical and Modularly-Minimal Vertex Colorings", arXiv:2004.06340 (2020), Section 2, Corollary cor:allCog, <https://doi.org/10.48550/arXiv.2004.06340>.
