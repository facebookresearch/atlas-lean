# Sparse covers: every ball of radius $\rho$ inside a cluster of diameter $(4k-2)\rho$, with overlap $2k\,n^{1/k}$

For every integer $k \ge 1$ and every scale, every $n$-vertex weighted graph has a cover by connected clusters of diameter at most $(4k-2)\rho$ such that every ball of radius $\rho$ lies inside some cluster and every vertex lies in at most $2k\,n^{1/k}$ clusters (Awerbuch and Peleg's sparse covers).

**Theorem (Awerbuch and Peleg, 1990).** Let $G = (V, E, w)$ be a connected undirected graph with $n$ vertices and positive edge weights, with shortest-path distance $d_G$ and balls $B_G(u, r) = \{v : d_G(u, v) \le r\}$. A cluster $C \subseteq V$ has strong diameter at most $\Delta$ if the induced subgraph $G[C]$ is connected and $d_{G[C]}(x, y) \le \Delta$ for all $x, y \in C$. For every integer $k \ge 1$ and every $\rho > 0$ there is a collection $\mathcal{C}$ of clusters such that

1. every cluster of $\mathcal{C}$ has strong diameter at most $(4k - 2)\rho$;
2. for every vertex $u$ there is a cluster $C \in \mathcal{C}$ with $B_G(u, \rho) \subseteq C$;
3. every vertex belongs to at most $2k\, n^{1/k}$ clusters of $\mathcal{C}$.

For $n \ge 2$ and $k = \max\{1, \lceil \log_2 n \rceil\}$ this gives clusters of diameter $O(\rho \log n)$ in which every vertex lies in $O(\log n)$ clusters, since then $n^{1/k} \le 2$. For $n = 1$ the single cluster $V$ works.

## Expansion

The construction coarsens the initial cover $\mathcal S$ of $G$ by all balls $B_G(u, \rho)$, and runs in phases. A phase starts with the collection $\mathcal R$ of balls not yet covered and a working copy $\mathcal U := \mathcal R$. While $\mathcal U$ is nonempty, it picks a ball of $\mathcal U$ as a kernel $\mathcal Y$ and repeatedly replaces $\mathcal Y$ by $\mathcal Z$, the set of balls of $\mathcal U$ that meet $\bigcup \mathcal Y$, stopping at the first step at which $|\mathcal Z| \le n^{1/k} |\mathcal Y|$ (counting balls); it then outputs the cluster $\bigcup \mathcal Y$, removes the balls of $\mathcal Y$ from $\mathcal R$ (they are now covered), and removes the balls of $\mathcal Z$ from $\mathcal U$ for the rest of the phase. Since $|\mathcal Y|$ multiplies by more than $n^{1/k}$ at every non-final step and never exceeds $n$, there are at most $k - 1$ enlargements, so every ball of $\mathcal Y$ is within $k - 1$ ball-steps of the initial ball, which gives radius at most $(2k - 1)\rho$ around the initial centre and strong diameter at most $(4k - 2)\rho$: the cluster is a union of balls joined in chains, and each ball contains the shortest paths from its centre to its members, so the distances are realized inside the cluster. Every ball is eventually in some kernel, which gives item 2.

Within one phase the output clusters are pairwise disjoint: a later kernel consists of balls of $\mathcal U$ that did not meet any earlier kernel union, since the balls meeting it were removed from $\mathcal U$. So a vertex lies in at most one cluster per phase, and the overlap of a vertex is at most the number of phases in which it lies in an output cluster. A simple count bounds the number of phases: every ball of $\mathcal U$ at the start of a phase lies in some $\mathcal Z$, and $|\mathcal Y| \ge |\mathcal Z| / n^{1/k}$, so each phase covers at least an $n^{-1/k}$ fraction of the remaining balls, giving $O(n^{1/k} \log n)$ phases. The sharper bound $2k\, n^{1/k}$ of item 3 needs the source's per-vertex charging argument, which charges each phase in which a given vertex is covered to the growth of the kernels around that vertex; the total-count growth bound alone does not exclude a vertex lying in many enlarged kernels.

In the source's terminology the result is a coarsening of an initial cover; the same clustering techniques yield sparse spanners, tree covers, regional matchings and diameter-based separators.

Key unstated prerequisites needed before this node is ready for formalization:

- Balls, strong and weak cluster diameter in weighted graphs, and coarsening of a cover.
- The layered kernel-growing procedure with its stopping rule and the resulting radius bound $(2k-1)\rho$.
- The charging argument bounding the number of clusters containing a vertex by $2k\,n^{1/k}$.

## Depends on

- [Network decomposition with weak or strong diameter](../local-distributed-algorithms/deterministic-network-decomposition/network-decomposition-weak-strong-diameter.md)

## Proof depends on

- [Network decomposition with weak or strong diameter](../local-distributed-algorithms/deterministic-network-decomposition/network-decomposition-weak-strong-diameter.md)

## Sources

- Baruch Awerbuch and David Peleg, "Sparse partitions", *Proceedings of the 31st Annual Symposium on Foundations of Computer Science (FOCS 1990)*, 1990, 503–513, [https://doi.org/10.1109/fscs.1990.89571](https://doi.org/10.1109/fscs.1990.89571) (main cover theorem).
- Arnold Filtser, "Scattering and Sparse Partitions, and Their Applications", *ACM Transactions on Algorithms* 20(4), 2024, 1–42, [https://doi.org/10.1145/3672562](https://doi.org/10.1145/3672562) (Section 1.1, paragraph on sparse covers and partitions, which restates the previous source's construction as a $(4k-2, 2k\,n^{1/k})$-strong sparse cover scheme for weighted graphs).
- Arnold Filtser, "Scattering and Sparse Partitions, and their Applications", arXiv version, [https://arxiv.org/abs/2001.04447v4](https://arxiv.org/abs/2001.04447v4) (Definition 3 for strong sparse covers; Section 1.1 and its footnote 8 for the parameters of the previous source).
