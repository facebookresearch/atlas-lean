# Running times for optimal coding trees

Let $X$ be a symmetric nonnegative Hi-C matrix with zero diagonal on $n$ consecutive bins, where $n$ and $k$ are positive integers. The task is to construct a coding tree on all $n$ bins that minimizes structural entropy subject to the specified constraints. Count constant time per child-entropy term in the precomputation.

1. For exactly $k$ leaves, with $k \le n$, the binary interval recurrence computes an optimal coding tree in $O(k^2 n^3)$ time.
2. For height at most $h$ and at most $k$ leaves, where $h$ is a positive integer, the bounded-height interval recurrence computes an optimal coding tree exactly in $O(n^4 k^2 h)$ time. The tree need not be binary.

## Depends on

- [Hi-C matrix](../../is-hi-cmatrix.md)
- [Consecutive bins](../../bins.md)
- [Coding tree](../../coding-tree.md)
- [Entropy of a child relative to its parent](../../node-entropy.md)
- [Structural entropy of a coding tree](../../entropy.md)
- [Optimal coding tree in a set](../../is-optimal.md)
- [Coding trees with a fixed leaf count](../../coding-trees.md)
- [Binary coding trees with a fixed leaf count](../../binary-trees.md)
- [Coding trees with height and leaf bounds](../../height-trees-at-most.md)

## Proof depends on

- [Binary interval recurrence](../../is-least-min-entropy-binary-trees.md)
- [Optimal tree at a minimizing split](../../is-optimal-node.md)
- [One-leaf case with bounded height](../../min-entropy-height-trees-one.md)
- [Bounded-height trees with at least two leaves](../../min-entropy-height-trees-succ.md)
- [Interval recurrence for children of bounded height](../../is-least-min-forest-entropy.md)
- [Minimum over feasible leaf counts](../../is-least-min-entropy-height-trees-at-mos.md)

## Sources

- Y. W. Zhang, M. B. Wang, S. C. Li, "SuperTAD: robust detection of hierarchical topologically associated domains with optimized structural information", Genome Biology 22:45 (2021), Methods, Eqs (1)–(6), Lemmas 1–3 and Theorems 1–2, <https://doi.org/10.1186/s13059-020-02234-6>, PMCID PMC7831269.
