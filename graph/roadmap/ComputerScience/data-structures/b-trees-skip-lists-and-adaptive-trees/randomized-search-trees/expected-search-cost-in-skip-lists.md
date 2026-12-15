# Expected search cost in a skip list

Store $n\ge 1$ distinct ordered keys in a skip list. Give each key an independent tower height $h\ge 1$ with $\Pr[h\ge i]=2^{-(i-1)}$ for $i\ge 1$, so a key appears on every level from $1$ through $h$. Here level $i$ is level $i-1$ in the library's zero-based convention; membership at that level is $h>i-1$. For a fixed query key, chosen independently of the tower heights, start at the header at the highest occupied level. At each level advance while the next key is strictly below the query, then drop to the next level; at the bottom test the next key for equality. Count the forward hops and one-level drops of this search, not the running time of computing its suffix in a particular implementation. The expected number of these steps is $O(\log(n+1))$, uniformly over such queries, including queries for absent keys. For every height assignment, the list built from the heights is valid and stores exactly the given key-value pairs, and the search with its final equality test returns the same answer as lookup; that test adds at most one to the expected cost.

## Expansion

Statement prerequisites:

- [Skip list](../skip-list/skip-list.md)
- [Valid skip list](../skip-list/valid.md)
- [Skip-list search window](../skip-list/search-window.md), for the descending search and the resulting bottom-level suffix.
- [Skip-list lookup](../skip-list/lookup.md), for the final equality test.
- [Ordered-set specification](../../binary-search-trees-and-balanced-trees/dictionary-specification-records/ordered-set-spec.md)
- [Expected running time](../../../algorithm-design-and-optimization/randomized-algorithms/average-case-running-time/expected-time.md), for the expectation of the step count.

Proof prerequisites:

- Independent promotion by a fair coin at each level, the mean of a geometric waiting time, and the union bound on the maximum tower height.

## Proof sketch

Condition on the keys present at level $i$. Each independently continues to level $i+1$ with probability $1/2$. Among keys below the query, the search enters level $i$ at the last promoted key, or at the header if none was promoted. Its forward hops on that level are the trailing nonpromoted keys. The expected length of that run is at most $1$, since the probability of at least $j$ trailing failures is at most $2^{-j}$. Above level $1+\lceil\log_2 n\rceil$, one can instead bound the total number of forward hops by the number of keys reaching that cutoff level, which has expectation at most $1$: forward hops strictly increase the current key, even across level drops. The number of drops is at most the maximum tower height. A union bound gives $\Pr[\max h\ge i]\le n2^{-(i-1)}$, so its expectation is $O(\log(n+1))$.

## Sources

- W. Pugh, [*Skip Lists: A Probabilistic Alternative to Balanced Trees*](https://doi.org/10.1145/78973.78977), *Communications of the ACM* 33(6):668–676, 1990, Figure 2 (search), “Analysis of Expected Search Cost” (backward traversal and the maximum-level bound), and “Number of Comparisons.”
