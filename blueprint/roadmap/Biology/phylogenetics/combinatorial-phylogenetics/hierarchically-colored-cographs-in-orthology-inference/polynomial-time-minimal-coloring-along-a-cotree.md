# Polynomial-time minimal coloring along a cotree

Computing the chromatic number of a general graph is hard, but a cograph comes with a cotree that describes how it is built. This page asks how fast, given a cograph and one of its binary cotrees, one can compute a coloring that uses the fewest colors at every node of that cotree.

**Definitions.** A (proper vertex) *coloring* of a graph $G=(V,E)$ is a surjective map $\sigma: V\to S$ with $\sigma(x)\neq\sigma(y)$ whenever $xy\in E$. For a vertex set or subgraph $W$, $\sigma(W)$ is the set of colors used on it. The *chromatic number* $\chi(G)$ is the least $|S|$ for which $G$ has a coloring. A *cograph* is $K_1$, a disjoint union of cographs, or a join of cographs. Equivalently, it has a cotree $(T,t)$: a rooted tree whose leaves are the vertices of $G$ and whose inner nodes are labeled $1$ (join) or $0$ (disjoint union). Each node $u$ induces the subgraph $G(u)$ of $G$ on the leaves below $u$. The cotree is *binary* if every inner node has exactly two children. A vertex coloring $\sigma$ is *hierarchical with respect to a binary cotree* $(T,t)$ if $(G,\sigma)$ is built along $(T,t)$ by the following rules, where $H_1$ and $H_2$ are the subgraphs induced at the two children of a node:
- (K1) a single colored vertex;
- (K2) a join $H_1 \Join H_2$ with $\sigma(V(H_1)) \cap \sigma(V(H_2)) = \emptyset$;
- (K3) a disjoint union $H_1 \,\dot\cup\, H_2$ with $\sigma(V(H_1)) \cap \sigma(V(H_2)) \in \{\sigma(V(H_1)), \sigma(V(H_2))\}$ (one color set contains the other).

A coloring is *minimal at every node* of $(T,t)$ if $|\sigma(G(u))| = \chi(G(u))$ for every node $u$ of $(T,t)$.

**Theorem.** Let a cograph $G$ be given together with a binary cotree $(T,t)$ of $G$. Then every cograph has a hierarchical coloring with respect to each of its binary cotrees, and one can be computed in polynomial time: from $G$ and $(T,t)$ one computes, in time polynomial in the size of $G$, a coloring of $G$ that is minimal at every node of $(T,t)$, and so hierarchical with respect to $(T,t)$.

## Sources

- Dulce I. Valdivia, Manuela Geiß, Maribel Hernández Rosales, Peter F. Stadler and Marc Hellmuth, "Hierarchical and Modularly-Minimal Vertex Colorings", arXiv:2004.06340 (2020), Section 2, Theorem Thm:Algo1 (with Theorem thm:mrc), <https://doi.org/10.48550/arXiv.2004.06340>.
