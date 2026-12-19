# Edge count in neighborhoods of sparse vertices

This page asks how many edges can lie inside the neighborhood of a vertex that is not dense. Here density is meant in the friend-edge sense that sparse-dense decompositions use in $(\Delta+1)$-coloring of graphs of maximum degree $\Delta$.

Let $G = (V, E)$ be a graph with maximum degree $\Delta$. Write $N(u)$ for the set of neighbors of a vertex $u$, and let $\varepsilon \in [0, 1)$. An edge $\{u, v\}$ is an *$\varepsilon$-friend edge* if $|N(u) \cap N(v)| \ge (1 - \varepsilon)\Delta$. A vertex is *$\varepsilon$-dense* if it is incident to at least $(1 - \varepsilon)\Delta$ $\varepsilon$-friend edges, and *$\varepsilon$-sparse* otherwise. The neighborhood $N(v)$ of a vertex $v$ *spans* the edges of $G$ that have both endpoints in $N(v)$, and $\binom{\Delta}{2} = \Delta(\Delta - 1)/2$.

**Lemma.** The neighborhood of every $\varepsilon$-sparse vertex spans at most $\binom{\Delta}{2} - \frac{1}{2}\varepsilon\Delta(\varepsilon\Delta - 1)$ edges, a nontrivial bound once $\varepsilon\Delta \ge 2$.

The cruder bound $(1 - \varepsilon^2)\binom{\Delta}{2}$ fails for small $\varepsilon\Delta$. In a triangle with $\varepsilon = 0.1$ no edge is a friend edge, so every vertex is $\varepsilon$-sparse, yet its neighborhood spans $1 > 0.99\binom{2}{2}$ edges.

## Proof sketch

Pad the neighborhood of a vertex $v$ that is not $\varepsilon$-dense with isolated dummy vertices to exactly $\Delta$ vertices. Since $v$ has fewer than $(1 - \varepsilon)\Delta$ friend edges, more than $\varepsilon\Delta$ of the padded vertices are dummies or neighbors $u$ with $|N(u) \cap N(v)| < (1 - \varepsilon)\Delta$. Each of them is non-adjacent to more than $\varepsilon\Delta - 1$ of the other $\Delta - 1$ padded vertices. Counting each missing pair at most twice gives at least $\frac{1}{2}\varepsilon\Delta(\varepsilon\Delta - 1)$ missing pairs when $\varepsilon\Delta \ge 1$, and the bound is trivial otherwise.

## Sources

- Sepehr Assadi, Yu Chen, Sanjeev Khanna, "Sublinear Algorithms for (Delta + 1) Vertex Coloring", SODA (2019), arXiv:1807.08886, Section 2, the proposition on $\varepsilon$-sparse vertices before Lemma 2.3.
