# Expected depth of a key in a treap or random binary search tree

Let $n\ge 1$ and let $x_1<\cdots<x_n$ be distinct keys. Give the keys independent priorities from the same continuous distribution and use the min-heap convention: the smallest priority is at the root. The resulting search tree has the same distribution as a binary search tree built by inserting the keys in uniformly random order. If depth is the number of edges from the root ($0$ at the root), then for $1\le k\le n$,

$$
\mathbb E[\operatorname{depth}(x_k)] = H_k + H_{n-k+1} - 2,
\qquad H_j=\sum_{i=1}^j \frac{1}{i}.
$$

## Expansion

Statement prerequisites:

- [Valid treap](../treap/valid.md)
- [Binary search tree built from a list](../../binary-search-trees-and-balanced-trees/binary-search-tree/from-list.md)
- [Uniformly random rearrangement of a list](../../../algorithm-design-and-optimization/randomized-algorithms/average-case-running-time/uniform-permutation.md)
- [Ordered-set specification](../../binary-search-trees-and-balanced-trees/dictionary-specification-records/ordered-set-spec.md)
- [Expected running time](../../../algorithm-design-and-optimization/randomized-algorithms/average-case-running-time/expected-time.md), for the expectation of a finite count.

Proof prerequisites:

- The relative order of independent priorities from the same continuous distribution is a uniform permutation; ties have probability zero.
- Linearity of expectation for a finite sum of indicator variables.

## Proof sketch

Only the priority order matters, so replacing the priorities by their natural-number ranks gives the same treap. Inserting the keys in increasing priority order also gives the same tree: the first inserted key is the root, and the same rule applies recursively to the keys on either side. The linked list constructor inserts from the end; reversing a uniform permutation preserves its distribution. A key $x_i$ other than $x_k$ is an ancestor of $x_k$ exactly when it has the smallest priority in the interval with endpoints $x_i$ and $x_k$. This has probability $1/(|i-k|+1)$. Summing over $i<k$ gives $H_k-1$, and summing over $i>k$ gives $H_{n-k+1}-1$. The source uses the opposite heap convention; reversing the priority order preserves its uniform distribution. Its ancestor count includes the key itself; the edge depth here does not.

## Sources

- R. Seidel and C. R. Aragon, [*Randomized Search Trees*](https://rtheunissen.github.io/bst/docs/references/1996_seidel_aragon.pdf), *Algorithmica* 16(4–5):464–497, 1996, the ancestor lemma and §4.1, Corollary 4.5 and Theorem 4.7(i).
