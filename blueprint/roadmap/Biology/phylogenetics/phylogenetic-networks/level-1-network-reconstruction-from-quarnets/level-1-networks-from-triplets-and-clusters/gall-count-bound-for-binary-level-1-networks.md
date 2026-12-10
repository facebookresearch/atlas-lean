# Gall-count bound for binary level-1 networks

This page relates the number of galls of a binary level-1 phylogenetic network to its number of leaves and its number of non-trivial cut arcs, and says when the relation is an equality.

A **phylogenetic network** on a finite leaf set $X$ is a rooted DAG with leaf set $X$ whose non-root interior vertices are split vertices (in-degree $1$, out-degree $\ge 2$) or hybrid vertices (in-degree $\ge 2$, out-degree $\ge 1$); a network with no hybrid vertex is a (phylogenetic) **tree**. It is **binary** if the root has out-degree $2$ and every other interior vertex has total degree $3$. A binary network is **level-1** if every biconnected component of its underlying undirected graph contains at most one hybrid vertex; it is assumed that every cycle has at least four vertices. A non-trivial biconnected component (one with more than one edge) is a **gall**; $g(N)$ is the number of galls. An **outgoing arc** of a gall $C$ is an arc whose tail, but not its head, is a vertex of $C$. An arc is a **cut arc** if deleting it disconnects the underlying graph, and **non-trivial** if its head is not a leaf; $c_N$ is the number of non-trivial cut arcs. Write $\mathcal L_1(n)$ for the binary level-1 networks on $n$ leaves.

**Theorem.** For $n \ge 2$ and $N \in \mathcal L_1(n)$, $g(N) \le n - c_N - 2$, with equality if $N$ is a tree or every gall has exactly three outgoing arcs.

## Sources

- P. Gambette, K. T. Huber, S. Kelk, "On the challenge of reconstructing level-1 phylogenetic networks from triplets and clusters", Journal of Mathematical Biology (2017), Theorem 3.2 (Section 3), <https://doi.org/10.1007/s00285-016-1068-3>, PMCID PMC5420025.
