# Weighted tree sum equals a Laplacian minor

This page asks how the normalising sum of the $\lambda$-uniform distribution over the spanning trees of a connected graph, a sum over exponentially many trees, can be expressed through a matrix built from the edge weights.

Let $G=(V,E)$ be connected, let $n=|V|$, and let $\mathcal{T}$ be its set of spanning trees. For $\lambda \in \mathbb{R}_{> 0}^{E}$ (a vector of positive reals indexed by the edges), $\lambda_e$ is its entry at the edge $e$. For a vertex $u$, $\mathbf{e}_u$ is the standard basis vector of $\mathbb{R}^{V}$ at $u$, and the sum over $e=uv$ runs over the edges $e$ of $G$ with endpoints $u$ and $v$. A principal $(n-1)\times(n-1)$ minor of a $V\times V$ matrix is the determinant of the matrix left after deleting the row and the column of one vertex.

**Theorem.** Let $\lambda \in \mathbb{R}_{> 0}^{E}$ and call the denominator the weighted tree sum $\sum_{T' \in \mathcal{T}}\prod_{e \in T'}\lambda_e$, the denominator of the $\lambda$-uniform distribution. By the weighted matrix-tree theorem the denominator equals any principal $(n-1)\times(n-1)$ minor of the weighted Laplacian $L_\lambda=\sum_{e=uv}\lambda_e(\mathbf{e}_u-\mathbf{e}_v)(\mathbf{e}_u-\mathbf{e}_v)^{\top}$.

## Depends on

- [Lambda-uniform distribution over spanning trees](lambda-uniform-distribution-over-spanning-trees.md)

## Proof depends on

- [Weighted matrix-tree theorem](../../../../GraphTheory/algebraic-graph-theory/part-01/effective-resistance-and-electrical-networks/weighted-matrix-tree.md)

## Sources

- Mohit Singh, Nisheeth K. Vishnoi, "Entropy, Optimization and Counting", STOC (2014), arXiv:1304.8108. Section 3, paragraph "The Spanning Tree Polytope".
