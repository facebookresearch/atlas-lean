# Quasi-best match graphs form a hereditary class

This page asks whether the class of quasi-best match graphs is closed under taking induced subgraphs. In other words, it asks whether deleting vertices from a qBMG always leaves a qBMG.

**Definitions.** Let $(T, \sigma)$ be a rooted tree with leaf set $L$ and leaf coloring $\sigma \colon L \to S$ (genes colored by their species), with ancestor order $\preceq_T$ (where $v \preceq_T w$ if $w$ lies on the path from the root to $v$) and last common ancestor $\mathrm{lca}_T$ (the $\preceq_T$-smallest common ancestor). A leaf $y$ is a *best match* of $x$ if $\sigma(x) \ne \sigma(y)$ and $\mathrm{lca}_T(x, y) \preceq_T \mathrm{lca}_T(x, y')$ for every leaf $y'$ with $\sigma(y') = \sigma(y)$. A *truncation map* $u_T \colon L \times S \to V(T)$ assigns to each leaf $x$ and color $s$ a vertex on the path from the root to $x$, with $u_T(x, \sigma(x)) = x$. A leaf $y$ is a *quasi-best match* of $x$ if $y$ is a best match of $x$ and $\mathrm{lca}_T(x, y) \preceq_T u_T(x, \sigma(y))$. The digraph on $L$ with an arc $xy$ for each quasi-best match is the *quasi-best match graph* (qBMG) $G(T, \sigma, u_T)$. A vertex-colored digraph $(G, \sigma)$ is a qBMG if $(G, \sigma) = G(T, \sigma, u_T)$ for some leaf-colored tree $(T, \sigma)$ and truncation map $u_T$. For a subset $W$ of the vertex set of $(G, \sigma)$, $(G, \sigma)[W]$ is the subgraph induced by $W$, colored by the restriction of $\sigma$ to $W$. A class of vertex-colored digraphs is *hereditary* if it contains every induced subgraph $(G, \sigma)[W]$ of each of its members $(G, \sigma)$.

**Theorem.** qBMGs form a hereditary class.

## Depends on

- [Best match graph of a leaf-colored tree](../best-match-graph.md)

## Proof depends on

- [Triple characterization of qBMGs](triple-characterization-of-qbmgs.md)

## Sources

- Annachiara Korchmaros, David Schaller, Marc Hellmuth and Peter F. Stadler, "Quasi-best match graphs", Discrete Applied Mathematics 331 (2023), 104–125, <https://doi.org/10.1016/j.dam.2023.01.015>; numbering as in arXiv:2109.10235: Corollary 3.6.
