# BMGs are the color-sink-free qBMGs

This page asks how best match graphs sit inside the larger class of quasi-best match graphs. It also asks which property of the out-neighborhoods singles them out.

**Definitions.** Let $(T, \sigma)$ be a rooted tree with leaf set $L$ and leaf coloring $\sigma \colon L \to S$ (genes colored by their species), with ancestor order $\preceq_T$ (where $v \preceq_T w$ if $w$ lies on the path from the root to $v$) and last common ancestor $\mathrm{lca}_T$ (the $\preceq_T$-smallest common ancestor). A leaf $y$ is a *best match* of $x$ if $\sigma(x) \ne \sigma(y)$ and $\mathrm{lca}_T(x, y) \preceq_T \mathrm{lca}_T(x, y')$ for every leaf $y'$ with $\sigma(y') = \sigma(y)$. A *truncation map* $u_T \colon L \times S \to V(T)$ assigns to each leaf $x$ and color $s$ a vertex on the path from the root to $x$, with $u_T(x, \sigma(x)) = x$. A leaf $y$ is a *quasi-best match* of $x$ if $y$ is a best match of $x$ and $\mathrm{lca}_T(x, y) \preceq_T u_T(x, \sigma(y))$. The digraph on $L$ with an arc $xy$ for each quasi-best match is the *quasi-best match graph* (qBMG) $G(T, \sigma, u_T)$; with the trivial truncation map (always the root) it is the best match graph (BMG). A vertex-colored digraph $(G, \sigma)$ is a qBMG if $(G, \sigma) = G(T, \sigma, u_T)$ for some leaf-colored tree $(T, \sigma)$ and truncation map $u_T$, and a BMG if this holds with the trivial truncation map. For a vertex-colored digraph $(G, \sigma)$ with vertex set $L$, write $N(x, s)$ for the set of out-neighbors of $x$ of color $s$. Colors range over $\sigma(L)$, the colors that occur on the vertices.

**Theorem.** Let $(G, \sigma)$ be a vertex-colored digraph. $(G, \sigma)$ is a BMG if and only if it is a qBMG that is *color-sink-free*: $N(x, s) \ne \emptyset$ for every $x$ and every color $s \ne \sigma(x)$.

## Depends on

- [Best match graph of a leaf-colored tree](../best-match-graph.md)

## Proof depends on

- [Is Best Match Graph](../informative-triple-characterization-of-best-match-graphs/is-best-match-graph.md)
- [Triple characterization of qBMGs](triple-characterization-of-qbmgs.md)

## Expansion

The BMG characterization by informative and forbidden triples needs color-sink-freeness in addition, and this theorem shows that this is the only difference.

## Sources

- Annachiara Korchmaros, David Schaller, Marc Hellmuth and Peter F. Stadler, "Quasi-best match graphs", Discrete Applied Mathematics 331 (2023), 104–125, <https://doi.org/10.1016/j.dam.2023.01.015>; numbering as in arXiv:2109.10235: Section 4, Theorem 4.3 and Corollary 4.4.
