# Hierarchical iff minimal along a binary cotree

In orthology inference, genes colored by their species must form a hierarchically colored cograph. This page asks how the colorings of a cograph that are hierarchical along a fixed binary cotree relate to the colorings that use the fewest colors at every node of that cotree.

**Definitions.** A (proper vertex) *coloring* of a graph $G=(V,E)$ is a surjective map $\sigma: V\to S$ with $\sigma(x)\neq\sigma(y)$ whenever $xy\in E$. For a vertex set or subgraph $W$, $\sigma(W)$ is the set of colors used on it. The *chromatic number* $\chi(G)$ is the least $|S|$ for which $G$ has a coloring. A *cograph* is $K_1$, a disjoint union of cographs, or a join of cographs. Equivalently, it has a cotree $(T,t)$: a rooted tree whose leaves are the vertices of $G$ and whose inner nodes are labeled $1$ (join) or $0$ (disjoint union). Each node $u$ induces the subgraph $G(u)$ of $G$ on the leaves below $u$. The cotree is *binary* if every inner node has exactly two children. A vertex coloring $\sigma$ is *hierarchical with respect to a binary cotree* $(T,t)$ if $(G,\sigma)$ is built along $(T,t)$ by the following rules, where $H_1$ and $H_2$ are the subgraphs induced at the two children of a node:
- (K1) a single colored vertex;
- (K2) a join $H_1 \Join H_2$ with $\sigma(V(H_1)) \cap \sigma(V(H_2)) = \emptyset$;
- (K3) a disjoint union $H_1 \,\dot\cup\, H_2$ with $\sigma(V(H_1)) \cap \sigma(V(H_2)) \in \{\sigma(V(H_1)), \sigma(V(H_2))\}$ (one color set contains the other).

A coloring is *minimal at* a node $u$ of $(T,t)$ if $|\sigma(G(u))| = \chi(G(u))$.

**Theorem.** Let $G$ be a cograph and $(T,t)$ a binary cotree of $G$. A coloring hierarchical with respect to a binary cotree $(T,t)$ uses $\chi(G)$ colors, and indeed $|\sigma(G(u))| = \chi(G(u))$ at every cotree node $u$. Conversely, a coloring that is minimal at every node of $(T,t)$ is hierarchical with respect to $(T,t)$.

## Expansion

The two cotree operations behave differently for coloring. A join forces disjoint color sets, so $\chi$ adds. A disjoint union allows color reuse, and $\chi$ is the maximum over the parts. Rule (K3) says that, at a union, the smaller color set must be reused inside the larger one, which is exactly what keeps the count at $\chi$ at every node.

## Sources

- Dulce I. Valdivia, Manuela Geiß, Maribel Hernández Rosales, Peter F. Stadler and Marc Hellmuth, "Hierarchical and Modularly-Minimal Vertex Colorings", arXiv:2004.06340 (2020), Section 2, Theorem thm:mrc (with Theorem thm:hc-implies-chrom and Corollary cor:chi(G(u))), <https://doi.org/10.48550/arXiv.2004.06340>.
