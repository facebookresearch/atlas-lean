# Expanded nodes of an exploration tree

Let $K \ge 1$ be an integer and $T$ an [exploration tree](exploration-trees.md) for the branching factor $K$. Its
*expanded nodes* are its nodes that are not leaves of $T$, that is, the nodes of $T$ at least one of whose children
belongs to $T$.

## Sources

- R. Munos, *Optimistic optimization of a deterministic function without the knowledge of its smoothness*, Advances in
  Neural Information Processing Systems 24 (NeurIPS 2011), Section 3.1, where the leaves of the tree, the nodes whose
  children are not in it, are the nodes that can be expanded, and Section 3.2, where the proof of Theorem 1 and Remark 1
  speak of the nodes the algorithm has expanded.

## Depends on

- [Exploration trees](exploration-trees.md)
