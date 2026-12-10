# qBMGs as BMGs with emptied color neighborhoods

This page compares quasi-best match graphs with best match graphs on the same colored vertex set. It asks how the out-neighborhoods of a qBMG, taken one vertex and one color at a time, relate to those of some best match graph.

**Definitions.** Let $(T, \sigma)$ be a rooted tree with leaf set $L$ and leaf coloring $\sigma \colon L \to S$ (genes colored by their species), with ancestor order $\preceq_T$ (where $v \preceq_T w$ if $w$ lies on the path from the root to $v$) and last common ancestor $\mathrm{lca}_T$ (the $\preceq_T$-smallest common ancestor). A leaf $y$ is a *best match* of $x$ if $\sigma(x) \ne \sigma(y)$ and $\mathrm{lca}_T(x, y) \preceq_T \mathrm{lca}_T(x, y')$ for every leaf $y'$ with $\sigma(y') = \sigma(y)$. A *truncation map* $u_T \colon L \times S \to V(T)$ assigns to each leaf $x$ and color $s$ a vertex on the path from the root to $x$, with $u_T(x, \sigma(x)) = x$. A leaf $y$ is a *quasi-best match* of $x$ if $y$ is a best match of $x$ and $\mathrm{lca}_T(x, y) \preceq_T u_T(x, \sigma(y))$. The digraph on $L$ with an arc $xy$ for each quasi-best match is the *quasi-best match graph* (qBMG) $G(T, \sigma, u_T)$; with the trivial truncation map (always the root) it is the best match graph (BMG). A vertex-colored digraph $(G, \sigma)$ is a qBMG if $(G, \sigma) = G(T, \sigma, u_T)$ for some leaf-colored tree $(T, \sigma)$ and truncation map $u_T$, and a BMG if this holds with the trivial truncation map. For a vertex-colored digraph $(H, \sigma)$, write $N_H(x, s)$ for the set of out-neighbors of $x$ in $H$ of color $s$.

**Theorem.** Let $(G, \sigma)$ be a vertex-colored digraph. $(G, \sigma)$ is a qBMG if and only if there is a BMG $(\tilde G, \sigma)$ on the same vertex set such that for every $x$ and color $s$, either $N_G(x, s) = N_{\tilde G}(x, s)$ or $N_G(x, s) = \emptyset$.

## Depends on

- [Best match graph of a leaf-colored tree](../best-match-graph.md)

## Proof depends on

- [Best match graph of a leaf-colored tree](../best-match-graph.md)

## Expansion

Truncation models gene loss or incomplete sampling: once the search for a best match of $x$ in species $s$ climbs above $u_T(x, s)$, the match is discarded, so qBMGs keep only best matches that are "close enough". A truncation can delete the whole color-$s$ neighborhood of $x$ but never a proper part of it, which is the theorem above.

## Sources

- Annachiara Korchmaros, David Schaller, Marc Hellmuth and Peter F. Stadler, "Quasi-best match graphs", Discrete Applied Mathematics 331 (2023), 104–125, <https://doi.org/10.1016/j.dam.2023.01.015>; numbering as in arXiv:2109.10235: Theorem 3.4.
