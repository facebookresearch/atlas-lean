# Treewidth of a graph

Let $G$ be a nonempty simple undirected graph, possibly infinite. A tree decomposition of $G$ consists of a nonempty, possibly infinite tree $T$ and a nonempty bag $B_t\subseteq V(G)$ for every vertex $t$ of $T$. The bags cover $V(G)$, each edge of $G$ has both endpoints in at least one bag, and for every $v\in V(G)$ the nodes $t$ with $v\in B_t$ form a connected subtree of $T$. The treewidth of $G$ is the least integer $k\ge 0$ for which such a decomposition has $|B_t|\le k+1$ at every node $t$, or $\infty$ if no such integer exists.

## Depends on

None.

## Proof depends on

None.

## Sources

- Jérémie Chalopin and Victor Chepoi, "1-Safe Petri Nets and Special Cube Complexes: Equivalence and Applications", ACM Transactions on Computational Logic 20(3) (2019), doi:10.1145/3322095, arXiv:1810.03395v2, Section 9.2, p. 28.
