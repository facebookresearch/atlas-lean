# Expected height of a treap or random binary search tree

There is a real constant $C$ with the following property. Let $n\ge 1$ and let $x_1<\cdots<x_n$ be distinct keys, and take either the [random treap model or the random-insertion binary search tree model](expected-depth-in-random-search-trees.md) on these keys. Let the height of the tree be the maximum of the key depths, measured in edges from the root. Then the expected height is at most $C\log(n+1)$, with the natural logarithm. The constant $C$ does not depend on $n$, on the keys or on the common continuous priority distribution.

## Proof sketch

For a sufficiently large absolute constant $c$, the probability that a specified key has depth above $c\log n$ is $O(n^{-3})$, uniformly in its rank. The probability that the height exceeds that threshold is therefore $O(n^{-2})$. Height is always at most $n-1$, so the contribution to the expectation above the threshold is bounded. This argument uses a tail bound; a logarithmic bound on the mean depth of each key alone does not bound the mean of their maximum.

## Sources

- R. Seidel and C. R. Aragon, [*Randomized Search Trees*](https://rtheunissen.github.io/bst/docs/references/1996_seidel_aragon.pdf), *Algorithmica* 16(4–5):464–497, 1996, §4.1, Lemma 4.8 and the height discussion immediately following its proof.
