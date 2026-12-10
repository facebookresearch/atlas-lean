# k-edge-connectivity certificate

This page fixes what it means for a spanning subgraph of an undirected multigraph to keep the edge-connectivity between every pair of vertices of the graph, up to a given bound $k$. This is the property that a sparse connectivity certificate must have.

Let $G = (V, E)$ be an undirected multigraph and $k \ge 1$ an integer. A *spanning subgraph* $H \subseteq G$ is a subgraph with vertex set $V$ whose edges are edges of $G$. For $S \subseteq V$, $\partial_G S$ is the set of edges of $G$ with one endpoint in $S$ and the other in $V \setminus S$, and $\partial_H S$ is the same set taken in $H$. For distinct $x, y \in V$, $\lambda_G(x, y)$ is the edge-connectivity between $x$ and $y$ in $G$: the minimum of $|\partial_G S|$ over all $S \subseteq V$ that contain exactly one of $x$ and $y$. By Menger's theorem, this is also the largest number of edge-disjoint paths from $x$ to $y$ in $G$. $\lambda_H(x, y)$ is the same quantity taken in $H$.

**Definition.** A spanning subgraph $H \subseteq G$ is a *$k$-edge-connectivity certificate* of $G$ if for all distinct $x, y \in V$ we have $\lambda_H(x, y) \ge \min\{\lambda_G(x, y), k\}$, equivalently (by Menger's theorem) $|\partial_H S| \ge \min\{|\partial_G S|, k\}$ for every $S \subseteq V$.

## Depends on

- [Edge cuts separating two vertices](../menger-s-theorem/is-stedge-cut.md)

## Proof depends on

None.

## Sources

- C. Chekuri, C. Xu, "Computing Minimum Cuts in Hypergraphs", arXiv:1607.08682v3, Section 1 (Introduction), paragraph 'Sparsification and fast algorithm for small mincuts' (local-connectivity form $\lambda_{G'}(s,t) \ge \min\{k, \lambda_G(s,t)\}$).
- G. Bezdrighin, M. Elkin, M. Ghaffari, C. Grunau, B. Haeupler, S. Ilchi, V. Rozhoň, "Deterministic Distributed Sparse and Ultra-Sparse Spanners and Connectivity Certificates", arXiv:2204.14086v2, Section 'Connectivity Certificates' (cut form).
