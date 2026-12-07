# Exploration trees

Let $K$ be a natural number, such as the branching factor of a [hierarchical partition](hierarchical-partition.md): the
*nodes* are the pairs $(h, i)$ of integers with $h \ge 0$ and $0 \le i \le K^h - 1$, and the *children* of a node
$(h, i)$ are the $K$ nodes $(h + 1, Ki + k)$, $0 \le k \le K - 1$. For a set $T$ of nodes, a *leaf* of $T$ is a node of
$T$ none of whose children belongs to $T$, and *expanding* a leaf $(h, i)$ of $T$ means replacing $T$ by
$T \cup \{(h + 1, Ki + k) : 0 \le k \le K - 1\}$, the set $T$ with the $K$ children of $(h, i)$ added. An *exploration
tree* is a set of nodes obtained from $\{(0, 0)\}$ by finitely many expansions of leaves.

The sources take $K \ge 1$, a special case. For $K = 0$ a node has no children, so expanding a leaf adds nothing.

## Sources

- R. Munos, *Optimistic optimization of a deterministic function without the knowledge of its smoothness*, Advances in
  Neural Information Processing Systems 24 (NeurIPS 2011), Section 3.1.
- R. Munos, *From Bandits to Monte-Carlo Tree Search: The Optimistic Principle Applied to Optimization and Planning*,
  Foundations and Trends in Machine Learning 7(1), 2014, 1–129 (HAL hal-00747575v5,
  <https://hal.science/hal-00747575v5>), Section 3.3.
