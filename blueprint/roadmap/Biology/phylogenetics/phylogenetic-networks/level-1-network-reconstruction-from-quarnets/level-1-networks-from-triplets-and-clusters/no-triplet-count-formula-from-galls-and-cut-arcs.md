# No triplet-count formula from galls and cut arcs

This page asks whether the number of rooted triplets displayed by a binary level-1 phylogenetic network is determined by its numbers of leaves, galls and non-trivial cut arcs.

A **phylogenetic network** on a finite leaf set $X$ is a rooted DAG with leaf set $X$ whose non-root interior vertices are split vertices (in-degree $1$, out-degree $\ge 2$) or hybrid vertices (in-degree $\ge 2$, out-degree $\ge 1$); a network with no hybrid vertex is a **phylogenetic tree**. It is **binary** if the root has out-degree $2$ and every other interior vertex has total degree $3$. A binary network is **level-1** if every biconnected component of its underlying undirected graph contains at most one hybrid vertex; it is assumed that every cycle has at least four vertices. A non-trivial biconnected component (one with more than one edge) is a **gall**. An arc is a **cut arc** if deleting it disconnects the underlying graph, and **non-trivial** if its head is not a leaf; $c_N$ is the number of non-trivial cut arcs. Write $\mathcal L_1(n)$ for the binary level-1 networks on $n$ leaves. A **rooted triplet** is a binary phylogenetic tree on three leaves of $X$; it is **displayed** by $N$ if some subgraph of $N$ is a subdivision of it, that is, the triplet is obtained from that subgraph by repeatedly suppressing vertices of in-degree and out-degree $1$.

**Proposition.** For every $n \ge 6$ there are $N_1, N_2 \in \mathcal L_1(n)$ with the same numbers of galls and of non-trivial cut arcs but $|\mathcal R(N_1)| \ne |\mathcal R(N_2)|$, where $\mathcal R(N)$ is the set of rooted triplets displayed by $N$.

## Expansion

The softwired cluster count depends only on $n$ and $c_N$, but two networks that differ only in which side of a gall a pendant subtree hangs from can induce different numbers of triplets, so no comparable formula exists for $|\mathcal R(N)|$.

## Sources

- P. Gambette, K. T. Huber, S. Kelk, "On the challenge of reconstructing level-1 phylogenetic networks from triplets and clusters", Journal of Mathematical Biology (2017), Proposition 4.2 (Section 4.2), <https://doi.org/10.1007/s00285-016-1068-3>, PMCID PMC5420025.
