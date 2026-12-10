# Triple characterization of qBMGs

This page asks which properly colored digraphs are quasi-best match graphs. It answers the question through two sets of rooted triples that are read off from the graph, the informative and the forbidden triples, and through the trees that relate to them.

**Definitions.** Let $(T, \sigma)$ be a rooted tree with leaf set $L$ and leaf coloring $\sigma \colon L \to S$ (genes colored by their species), with ancestor order $\preceq_T$ (where $v \preceq_T w$ if $w$ lies on the path from the root to $v$), its strict version $\prec_T$, and last common ancestor $\mathrm{lca}_T$ (the $\preceq_T$-smallest common ancestor). A leaf $y$ is a *best match* of $x$ if $\sigma(x) \ne \sigma(y)$ and $\mathrm{lca}_T(x, y) \preceq_T \mathrm{lca}_T(x, y')$ for every leaf $y'$ with $\sigma(y') = \sigma(y)$. A *truncation map* $u_T \colon L \times S \to V(T)$ assigns to each leaf $x$ and color $s$ a vertex on the path from the root to $x$, with $u_T(x, \sigma(x)) = x$. A leaf $y$ is a *quasi-best match* of $x$ if $y$ is a best match of $x$ and $\mathrm{lca}_T(x, y) \preceq_T u_T(x, \sigma(y))$. The digraph on $L$ with an arc $xy$ for each quasi-best match is the *quasi-best match graph* (qBMG) $G(T, \sigma, u_T)$. A vertex-colored digraph $(G, \sigma)$ is a qBMG if $(G, \sigma) = G(T, \sigma, u_T)$ for some leaf-colored tree $(T, \sigma)$ and truncation map $u_T$; then $(T, \sigma, u_T)$ *explains* $(G, \sigma)$. A vertex-colored digraph is *properly colored* if no arc joins two vertices of the same color. A *triple* $ab|c$ is the rooted tree on three leaves $a, b, c$ in which $a$ and $b$ are siblings below the root. A tree $T$ *displays* $ab|c$ if $a, b, c$ are pairwise distinct leaves of $T$ and $\mathrm{lca}_T(a, b) \prec_T \mathrm{lca}_T(a, c) = \mathrm{lca}_T(b, c)$. For a properly colored digraph $(G, \sigma)$ with vertex set $L$ and arc set $E(G)$, the trees considered have leaf set $L$, and the *informative* and *forbidden* triples are

$$\mathscr{R}(G,\sigma) = \{ab|b' : \sigma(a) \ne \sigma(b) = \sigma(b'),\ ab \in E(G),\ ab' \notin E(G)\},$$

$$\mathscr{F}(G,\sigma) = \{ab|b' : \sigma(a) \ne \sigma(b) = \sigma(b'),\ b \ne b',\ ab, ab' \in E(G)\}.$$

**Theorem.** A properly colored digraph $(G, \sigma)$ is a qBMG if and only if the pair $(\mathscr{R}(G,\sigma), \mathscr{F}(G,\sigma))$ is consistent, i.e. some tree displays every triple in $\mathscr{R}$ and none in $\mathscr{F}$. Every such tree explains $(G, \sigma)$ with a suitable truncation map.

## Depends on

- [Best match graph of a leaf-colored tree](../best-match-graph.md)

## Proof depends on

- [Best match graph of a leaf-colored tree](../best-match-graph.md)

## Expansion

Every explaining tree must separate $b$ from $b'$ below $a$ when $a$ prefers $b$, and must not separate two equally good matches, which gives the triple conditions.

## Sources

- Annachiara Korchmaros, David Schaller, Marc Hellmuth and Peter F. Stadler, "Quasi-best match graphs", Discrete Applied Mathematics 331 (2023), 104–125, <https://doi.org/10.1016/j.dam.2023.01.015>; numbering as in arXiv:2109.10235: Theorem 4.2.
