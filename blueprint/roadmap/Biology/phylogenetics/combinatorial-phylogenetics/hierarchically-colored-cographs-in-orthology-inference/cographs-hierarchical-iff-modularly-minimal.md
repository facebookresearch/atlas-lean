# Cographs: hierarchical iff modularly minimal

Hierarchical colorings were first defined along cotrees of cographs, and then for arbitrary graphs through the modular decomposition. This page asks how, on a cograph, the cotree-based and the module-based notions of a hierarchical or minimal coloring compare.

**Definitions.** A (proper vertex) *coloring* of a graph $G=(V,E)$ is a surjective map $\sigma: V\to S$ with $\sigma(x)\neq\sigma(y)$ whenever $xy\in E$. For a vertex set or subgraph $W$, $\sigma(W)$ is the set of colors used on it. The *chromatic number* $\chi(G)$ is the least $|S|$ for which $G$ has a coloring. A *cograph* is $K_1$, a disjoint union of cographs, or a join of cographs. Equivalently, it has a cotree $(T,t)$: a rooted tree whose leaves are the vertices of $G$ and whose inner nodes are labeled $1$ (join) or $0$ (disjoint union). Each node $u$ induces the subgraph $G(u)$ of $G$ on the leaves below $u$. The cotree is *binary* if every inner node has exactly two children. A vertex coloring $\sigma$ is *hierarchical with respect to a binary cotree* $(T,t)$ if $(G,\sigma)$ is built along $(T,t)$ by the following rules, where $H_1$ and $H_2$ are the subgraphs induced at the two children of a node:
- (K1) a single colored vertex;
- (K2) a join $H_1 \Join H_2$ with $\sigma(V(H_1)) \cap \sigma(V(H_2)) = \emptyset$;
- (K3) a disjoint union $H_1 \,\dot\cup\, H_2$ with $\sigma(V(H_1)) \cap \sigma(V(H_2)) \in \{\sigma(V(H_1)), \sigma(V(H_2))\}$ (one color set contains the other).

A coloring is *minimal along* a cotree $(T,t)$ if $|\sigma(G(u))| = \chi(G(u))$ at every node $u$ of $(T,t)$.

A non-empty vertex set $X\subseteq V$ is a *module* of $G$ if every vertex outside $X$ is adjacent either to all vertices of $X$ or to none of them. It is a *strong module* if it overlaps no other module $X'$, that is, $X\cap X'\in\{X,X',\emptyset\}$. $G[X]$ is the subgraph induced by $X$, and a strong module is *disconnected* if $G[X]$ is disconnected. For $|X|>1$, the *maximal strong submodules* of $G[X]$ are the inclusion-maximal strong modules of $G[X]$ other than $X$. They partition $X$, and when $G[X]$ is disconnected they are its connected components.

For an arbitrary graph, a coloring is *hierarchical* if for every disconnected strong module $G[X]$ some maximal strong submodule $M_j$ has $\sigma(M_i) \subseteq \sigma(M_j)$ for all maximal strong submodules $M_i$ of $G[X]$. It is *modularly minimal* if $|\sigma(G[X])| = \chi(G[X])$ for every strong module $X$ (modules that overlap no other module).

**Theorem.** Let $G$ be a cograph. For a coloring $\sigma$ of $G$, the following are equivalent: $\sigma$ is hierarchical with respect to some binary cotree; $\sigma$ is minimal along that cotree; $\sigma$ is modularly minimal; $\sigma$ is hierarchical.

## Expansion

Strong modules of a cograph are exactly the cotree-node subgraphs, which gives the equivalence with modular minimality.

## Sources

- Dulce I. Valdivia, Manuela Geiß, Maribel Hernández Rosales, Peter F. Stadler and Marc Hellmuth, "Hierarchical and Modularly-Minimal Vertex Colorings", arXiv:2004.06340 (2020), Section 3, Theorem thm:hc-modmin, <https://doi.org/10.48550/arXiv.2004.06340>.
