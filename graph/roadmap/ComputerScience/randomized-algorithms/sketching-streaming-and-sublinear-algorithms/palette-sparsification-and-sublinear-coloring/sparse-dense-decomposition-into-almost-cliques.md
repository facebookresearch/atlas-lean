# Sparse-dense decomposition into almost-cliques

This page asks how the vertices of a graph of maximum degree $\Delta$ split into two kinds: vertices whose neighborhoods are far from a clique, and dense clusters that are close to cliques of size about $\Delta$. This split is used in distributed and sublinear $(\Delta+1)$-coloring.

Let $G = (V, E)$ be a graph with maximum degree $\Delta$. Write $N(u)$ for the set of neighbors of a vertex $u$, and let $\varepsilon \in [0, 1)$. An edge $\{u, v\}$ is an *$\varepsilon$-friend edge* if $|N(u) \cap N(v)| \ge (1 - \varepsilon)\Delta$. A vertex is *$\varepsilon$-dense* if it is incident to at least $(1 - \varepsilon)\Delta$ $\varepsilon$-friend edges, and *$\varepsilon$-sparse* otherwise. Below, $\sqcup$ denotes disjoint union and $|K_i|$ the number of vertices of $K_i$. A non-neighbor of $v$ inside $K_i$ is a vertex of $K_i$ other than $v$ that is not adjacent to $v$.

**Theorem.** For $0 \le \varepsilon < 1/10$, so that the Harris–Schneider–Su analysis applies to the parameter $2\varepsilon < 1/5$, every graph of maximum degree $\Delta \ge 1$ admits a partition

$$
V = V^{\mathrm{sparse}}_{\star} \sqcup K_1 \sqcup \dots \sqcup K_k
$$

such that every vertex of $V^{\mathrm{sparse}}_{\star}$ is $\varepsilon$-sparse, every $2\varepsilon$-sparse vertex lies in $V^{\mathrm{sparse}}_{\star}$, and every *almost-clique* $K_i$ satisfies

1. $(1 - \varepsilon)\Delta \le |K_i| \le (1 + 6\varepsilon)\Delta$;
2. every $v \in K_i$ has at most $7\varepsilon\Delta$ neighbors outside $K_i$;
3. every $v \in K_i$ has at most $6\varepsilon\Delta$ non-neighbors inside $K_i$.

The hypothesis $\Delta \ge 1$ is needed. In an edgeless graph ($\Delta = 0$) every vertex meets both density thresholds vacuously, since $(1 - \varepsilon)\Delta = 0$. So it is $\varepsilon$-dense and not $\varepsilon$-sparse, yet it cannot lie in an almost-clique, whose size is at most $(1 + 6\varepsilon)\Delta = 0$. So no such partition exists for a nonempty edgeless graph, which is therefore excluded; it needs no decomposition.

## Proof sketch

Take the connected components of the graph of $2\varepsilon$-friend edges on the $2\varepsilon$-dense vertices. By the Harris–Schneider–Su analysis, valid since $2\varepsilon < 1/5$, every vertex of such a component has at most $6\varepsilon\Delta$ non-neighbors inside it. Keep as almost-cliques the components that contain an $\varepsilon$-dense vertex $v$, and put all other vertices into $V^{\mathrm{sparse}}_{\star}$. The at least $(1 - \varepsilon)\Delta$ $\varepsilon$-friends of $v$ pairwise share $(1 - 2\varepsilon)\Delta$ neighbors, so they are $2\varepsilon$-dense and lie in the component of $v$. This gives the lower size bound. The upper size bound follows from the non-neighbor bound, and the outside-degree bound from the non-neighbor bound together with the lower size bound.

## Sources

- David G. Harris, Johannes Schneider, Hsin-Hao Su, "Distributed (Delta+1)-Coloring in Sublogarithmic Rounds", STOC (2016); J. ACM 65 (2018), Lemma 3.9 and Corollary 3.10 (for parameter below 1/5).
- Sepehr Assadi, Yu Chen, Sanjeev Khanna, "Sublinear Algorithms for (Delta + 1) Vertex Coloring", SODA (2019), arXiv:1807.08886, Lemma 2.3.
