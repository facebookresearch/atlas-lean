# Expected height of a treap or random binary search tree

In the [random treap or random-insertion binary search tree model](expected-depth-in-random-search-trees.md) on $n\ge 1$ distinct keys, let height be the maximum of the key depths, measured in edges from the root. The expected height is $O(\log(n+1))$, with an absolute constant independent of the keys and the common continuous priority distribution.

## Expansion

Statement prerequisites:

- [Expected depth of a key in a treap or random binary search tree](expected-depth-in-random-search-trees.md), for the model and depth convention.

Proof prerequisites:

- The upper-tail bound for the ancestor count of a fixed key in an unweighted randomized search tree, uniform over the key's rank.
- The union bound over the $n$ keys.

## Proof sketch

For a sufficiently large absolute constant $c$, the probability that a specified key has depth above $c\log n$ is $O(n^{-3})$, uniformly in its rank. The probability that the height exceeds that threshold is therefore $O(n^{-2})$. Height is always at most $n-1$, so the contribution to the expectation above the threshold is bounded. This argument uses a tail bound; a logarithmic bound on the mean depth of each key alone does not bound the mean of their maximum.

## Sources

- R. Seidel and C. R. Aragon, [*Randomized Search Trees*](https://rtheunissen.github.io/bst/docs/references/1996_seidel_aragon.pdf), *Algorithmica* 16(4–5):464–497, 1996, §4.1, Lemma 4.8 and the height discussion immediately following its proof.
