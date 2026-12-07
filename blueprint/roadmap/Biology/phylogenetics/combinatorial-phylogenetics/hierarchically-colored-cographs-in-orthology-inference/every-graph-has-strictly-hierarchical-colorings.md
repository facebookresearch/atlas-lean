# Every graph has strictly hierarchical colorings

Through the modular decomposition, hierarchical colorings extend from cographs to arbitrary graphs, together with a stricter variant. This page asks whether every graph has colorings of these two kinds.

**Definitions.** A (proper vertex) *coloring* of a graph $G=(V,E)$ is a surjective map $\sigma: V\to S$ with $\sigma(x)\neq\sigma(y)$ whenever $xy\in E$. For a vertex set $W$, $\sigma(W)$ is the set of colors used on it. A non-empty vertex set $X\subseteq V$ is a *module* of $G$ if every vertex outside $X$ is adjacent either to all vertices of $X$ or to none of them. It is a *strong module* if it overlaps no other module $X'$, that is, $X\cap X'\in\{X,X',\emptyset\}$. $G[X]$ is the subgraph induced by $X$, and a strong module is *disconnected* if $G[X]$ is disconnected. For $|X|>1$, the *maximal strong submodules* of $G[X]$ are the inclusion-maximal strong modules of $G[X]$ other than $X$. They partition $X$, and when $G[X]$ is disconnected they are its connected components.

A coloring is *hierarchical* if for every disconnected strong module $G[X]$ some maximal strong submodule $M_j$ has $\sigma(M_i) \subseteq \sigma(M_j)$ for all maximal strong submodules $M_i$ of $G[X]$. It is *strictly hierarchical* if for every disconnected strong module $G[X]$, $\sigma(M_i)\cap\sigma(M_j)\in\{\sigma(M_i),\sigma(M_j)\}$ for all maximal strong submodules $M_i,M_j$ of $G[X]$.

**Theorem.** Every graph, not only every cograph, admits a hierarchical, a strictly hierarchical coloring: it has a hierarchical coloring, and it has a strictly hierarchical coloring.

## Sources

- Dulce I. Valdivia, Manuela Geiß, Maribel Hernández Rosales, Peter F. Stadler and Marc Hellmuth, "Hierarchical and Modularly-Minimal Vertex Colorings", arXiv:2004.06340 (2020), Section 3, Theorem thm:strhier, <https://doi.org/10.48550/arXiv.2004.06340>.
