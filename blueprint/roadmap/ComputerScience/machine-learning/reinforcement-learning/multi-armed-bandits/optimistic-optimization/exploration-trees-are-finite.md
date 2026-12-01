# An exploration tree is finite

Let $K \ge 1$ be an integer. Every [exploration tree](exploration-trees.md) for the branching factor $K$ is a
[finite](../../../../../SetTheory/finite-sets/finite-set.md) set of nodes.

## Proof

By induction on the number of expansions: $\{(0, 0)\}$ is finite, and expanding a leaf $(h, i)$ of a finite set $T$ of
nodes gives the union of $T$ and of the set of the $K$ children of $(h, i)$. That set is the range of the map
$k \mapsto (h + 1, Ki + k)$ on $\{0, \dots, K - 1\}$, a finite type, so it is finite, and so is the union.

## Sources

- R. Munos, *Optimistic optimization of a deterministic function without the knowledge of its smoothness*, Advances in
  Neural Information Processing Systems 24 (NeurIPS 2011), Section 3.1, where the tree $T_t$ is built from the root by
  rounds that each add the $K$ children of a leaf; the finiteness is immediate from this construction.

## Depends on

- [Exploration trees](exploration-trees.md)
- [Finite set](../../../../../SetTheory/finite-sets/finite-set.md)

## Proof depends on

- [The range of a function on a finite type is finite](../../../../../SetTheory/finite-sets/finiteness-of-subsets-and-ranges/finite-range.md)
- [The union of two finite sets is finite](../../../../../SetTheory/finite-sets/finiteness-of-subsets-and-ranges/finite-union-product-finite.md)
