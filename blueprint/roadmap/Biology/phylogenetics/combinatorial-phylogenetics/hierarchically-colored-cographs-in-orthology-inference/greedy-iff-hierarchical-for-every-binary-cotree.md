# Greedy iff hierarchical for every binary cotree

A cograph usually has many binary cotrees, and a coloring can be hierarchical along one of them but not along another. This page asks which colorings of a cograph are hierarchical along all of its binary cotrees, and how they relate to greedy colorings.

**Definitions.** A (proper vertex) *coloring* of a graph $G=(V,E)$ is a surjective map $\sigma: V\to S$ with $\sigma(x)\neq\sigma(y)$ whenever $xy\in E$. For a vertex set or subgraph $W$, $\sigma(W)$ is the set of colors used on it. A *greedy coloring* of $G$ is obtained by ordering the set of colors and coloring the vertices of $G$, in some order, each with the first available color. A *cograph* is $K_1$, a disjoint union of cographs, or a join of cographs. Equivalently, it has a cotree $(T,t)$: a rooted tree whose leaves are the vertices of $G$ and whose inner nodes are labeled $1$ (join) or $0$ (disjoint union). Each node $u$ induces the subgraph $G(u)$ of $G$ on the leaves below $u$. The cotree is *binary* if every inner node has exactly two children. A vertex coloring $\sigma$ is *hierarchical with respect to a binary cotree* $(T,t)$ if $(G,\sigma)$ is built along $(T,t)$ by the following rules, where $H_1$ and $H_2$ are the subgraphs induced at the two children of a node:
- (K1) a single colored vertex;
- (K2) a join $H_1 \Join H_2$ with $\sigma(V(H_1)) \cap \sigma(V(H_2)) = \emptyset$;
- (K3) a disjoint union $H_1 \,\dot\cup\, H_2$ with $\sigma(V(H_1)) \cap \sigma(V(H_2)) \in \{\sigma(V(H_1)), \sigma(V(H_2))\}$ (one color set contains the other).

**Theorem.** Let $G$ be a cograph. A coloring of $G$ is a **greedy coloring** iff it is hierarchical with respect to **every** binary cotree of $G$.

## Expansion

Rule (K3) says that, at a union, the smaller color set must be reused inside the larger one. A greedy coloring satisfies this at every union, whatever binary cotree is chosen, because greedy coloring is hereditary on components and each component is colored with an initial segment of the colors.

## Sources

- Dulce I. Valdivia, Manuela Geiß, Maribel Hernández Rosales, Peter F. Stadler and Marc Hellmuth, "Hierarchical and Modularly-Minimal Vertex Colorings", arXiv:2004.06340 (2020), Section 2, Theorem thm:greedy, <https://doi.org/10.48550/arXiv.2004.06340>.
