# Softwired cluster count of level-1 networks

How many softwired clusters, other than the whole leaf set, does a binary level-1 phylogenetic network have? This page answers that question with an exact count.

A **phylogenetic network** on a finite leaf set $X$ is a rooted DAG with leaf set $X$ whose non-root interior vertices are split vertices (in-degree $1$, out-degree $\ge 2$) or hybrid vertices (in-degree $\ge 2$, out-degree $\ge 1$); a network with no hybrid vertex is a **phylogenetic tree**. It is **binary** if the root has out-degree $2$ and every other interior vertex has total degree $3$. A binary network is **level-1** if every biconnected component of its underlying undirected graph contains at most one hybrid vertex; it is assumed that every cycle has at least four vertices. A non-trivial biconnected component (one with more than one edge) is a **gall**. An arc is a **cut arc** if deleting it disconnects the underlying graph, and **non-trivial** if its head is not a leaf; $c_N$ is the number of non-trivial cut arcs of $N$. Write $n = |X|$ and $\mathcal L_1(n)$ for the binary level-1 networks on $n$ leaves.

For a vertex $v$ of $N$ let $C_N(v)$ be the set of leaves below $v$ (with $C_N(v) = \{v\}$ when $v$ is a leaf), and define $C_T(u)$ in the same way for a vertex $u$ of a tree $T$. A phylogenetic tree $T$ on $X$ is **displayed** by $N$ if some subgraph of $N$ is a subdivision of $T$, that is, $T$ is obtained from that subgraph by repeatedly suppressing vertices of in-degree and out-degree $1$. The **softwired cluster system** $\mathcal S(N)$ is the union of the cluster systems $\{C_T(u) : u \text{ a vertex of } T\}$ of all phylogenetic trees $T$ on $X$ displayed by $N$, and $\mathcal S(N)^- = \mathcal S(N) \setminus \{X\}$.

**Theorem.** For $n \ge 2$ and $N \in \mathcal L_1(n)$,

$$|\mathcal S(N)^-| = 3n - 4 - c_N.$$

## Expansion

Each vertex of $N$ contributes at most two softwired clusters, so $|\mathcal S(N)| = O(n)$. The exact formula follows by induction on the number of leaves, using restrictions of $N$ to subsets of its leaves: a simple network loses a leaf on its gall, and a network with a non-trivial cut arc is split at that arc into two smaller networks, while tracking which clusters disappear.

## Sources

- P. Gambette, K. T. Huber, S. Kelk, "On the challenge of reconstructing level-1 phylogenetic networks from triplets and clusters", Journal of Mathematical Biology (2017), Theorem 4.1 (Section 4.1), <https://doi.org/10.1007/s00285-016-1068-3>, PMCID PMC5420025.
