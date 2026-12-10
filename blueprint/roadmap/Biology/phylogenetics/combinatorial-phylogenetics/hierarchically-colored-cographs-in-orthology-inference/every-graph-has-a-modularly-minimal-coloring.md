# Every graph has a modularly-minimal coloring

A coloring may use the fewest colors on the whole graph but too many on some of its strong modules. This page asks whether every graph, cograph or not, has a coloring that uses the fewest colors on each of its strong modules at once.

**Definitions.** A (proper vertex) *coloring* of a graph $G=(V,E)$ is a surjective map $\sigma: V\to S$ with $\sigma(x)\neq\sigma(y)$ whenever $xy\in E$. For a subgraph $H$, $\sigma(H)$ is the set of colors used on its vertices. The *chromatic number* $\chi(G)$ is the least $|S|$ for which $G$ has a coloring. A non-empty vertex set $X\subseteq V$ is a *module* of $G$ if every vertex outside $X$ is adjacent either to all vertices of $X$ or to none of them. It is a *strong module* if it overlaps no other module $X'$, that is, $X\cap X'\in\{X,X',\emptyset\}$. $G[X]$ is the subgraph induced by $X$. A coloring is *modularly minimal* (modularly-minimal) if $|\sigma(G[X])| = \chi(G[X])$ for every strong module $X$ (modules that overlap no other module).

**Theorem.** Every graph, not only every cograph, admits a modularly-minimal coloring.

## Sources

- Dulce I. Valdivia, Manuela Geiß, Maribel Hernández Rosales, Peter F. Stadler and Marc Hellmuth, "Hierarchical and Modularly-Minimal Vertex Colorings", arXiv:2004.06340 (2020), Section 3, Theorem thm:allG-modmin, <https://doi.org/10.48550/arXiv.2004.06340>.
