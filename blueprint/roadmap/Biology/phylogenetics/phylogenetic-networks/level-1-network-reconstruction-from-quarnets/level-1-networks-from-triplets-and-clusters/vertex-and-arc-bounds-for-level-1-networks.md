# Vertex and arc bounds for level-1 networks

How many vertices and arcs can a proper binary level-1 phylogenetic network on $n$ leaves have? This page gives lower and upper bounds in terms of $n$ and says when they are attained.

A **phylogenetic network** on a finite leaf set $X$ is a rooted DAG with leaf set $X$ whose non-root interior vertices are split vertices (in-degree $1$, out-degree $\ge 2$) or hybrid vertices (in-degree $\ge 2$, out-degree $\ge 1$). It is **binary** if the root has out-degree $2$ and every other interior vertex has total degree $3$. A binary network is **level-1** if every biconnected component of its underlying undirected graph contains at most one hybrid vertex; it is assumed that every cycle has at least four vertices. A non-trivial biconnected component (one with more than one edge) is a **gall**. Write $\mathcal L_1(n)$ for the binary level-1 networks on $n$ leaves and $\mathcal L_1(n)^-$ for the proper ones (at least one hybrid vertex, $n \ge 3$). A network is **simple** if it is binary, has exactly one gall $C$, and every leaf is adjacent with a vertex of $C$. For $N = (V,A)$, $V$ is the vertex set and $A$ the arc set of $N$.

**Lemma.** For $n \ge 3$ and $N = (V,A) \in \mathcal L_1(n)^-$,

$$2n + 1 \le |V| \le 3n - 2, \qquad 2n + 1 \le |A| \le 3.5\,(n-1),$$

with equality throughout when $n = 3$, in which case $N$ is simple.

## Expansion

For a binary tree (no gall) there are $2n - 1$ vertices and $2(n-1)$ arcs; a simple level-1 network (one gall with every leaf hanging from it) has $|V| = |A| = 2n+1$, and general bounds follow by decomposing a proper network along its non-trivial cut arcs into simple pieces and trees and counting how each gall replaces tree vertices.

## Sources

- P. Gambette, K. T. Huber, S. Kelk, "On the challenge of reconstructing level-1 phylogenetic networks from triplets and clusters", Journal of Mathematical Biology (2017), Lemma 3.1 (Section 3), <https://doi.org/10.1007/s00285-016-1068-3>, PMCID PMC5420025.
