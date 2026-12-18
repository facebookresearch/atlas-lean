# Miller-Myers alignment with concave gap weights

Optimal alignment of two sequences with an arbitrary concave gap-cost function can be computed in O(n^2 log n) time instead of cubic time, by maintaining candidate gap origins whose dominance changes at most once.

Let $s,t$ be strings of length at most $n$, let substitution scores be arbitrary, and let a gap of length $k\ge1$ cost $w(k)$ where $w$ is concave: $w(k+1)-w(k)$ is nonincreasing in $k$. The optimal global alignment score satisfies a recurrence in which each cell minimizes over all gap lengths.

**Theorem (Miller–Myers, 1988).** Under the hypotheses above, the optimal alignment and its score can be computed in time

$$
O\big(n^2\log n\big),
$$

by keeping, for each row and column, an envelope of candidate gap origins in which a candidate, once dominated, stays dominated, and locating crossover points by binary search; the same holds for convex gap costs, and affine costs give the classical quadratic algorithm.

## Depends on

- [Gotoh with equal gap scores is Needleman–Wunsch](../../sequence-alignment/gotoh-affine-gap-alignment/gotoh-score-eq-nw-score.md)

## Proof depends on

- [Gotoh with equal gap scores is Needleman–Wunsch](../../sequence-alignment/gotoh-affine-gap-alignment/gotoh-score-eq-nw-score.md)

## Expansion

A sound expansion replaces this node with planned pages covering:

1. Alignment recurrences with general gap functions.
2. Dominance of candidate gap origins under concave weights and envelope structures.
3. O(n^2 log n) algorithm and correctness.

## Sources

- [W. Miller and E. W. Myers, *Sequence comparison with concave weighting functions*, Bulletin of Mathematical Biology (1988)](https://doi.org/10.1016/s0092-8240(88)80016-8)
