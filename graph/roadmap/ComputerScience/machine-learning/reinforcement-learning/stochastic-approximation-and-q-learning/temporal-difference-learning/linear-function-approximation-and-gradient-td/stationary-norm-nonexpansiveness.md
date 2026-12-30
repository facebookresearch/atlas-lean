# A transition matrix is nonexpansive in the stationary norm

Let $P$ be a stochastic matrix on a finite nonempty set $S$: its entries are nonnegative
and each row sums to one. Let $\pi$ be a stationary probability vector, so $\pi P=\pi$.
For real functions on $S$ put $D=\operatorname{diag}(\pi)$,
$\langle v,w\rangle_D=\sum_i\pi_i v_i w_i$ and $\|v\|_D=\sqrt{\langle v,v\rangle_D}$.
This is a seminorm if some weights vanish. Write $(Pv)_i=\sum_j P_{ij}v_j$.
For every $v$ the loss of squared norm is exactly

$$
\|v\|_D^2-\|Pv\|_D^2
=\sum_{i,j\in S}\pi_i P_{ij}\bigl(v_j-(Pv)_i\bigr)^2.
$$

In particular $\|P^n v\|_D\le\|v\|_D$ for every integer $n\ge 0$, without reversibility.

## Expansion

The two ingredients to separate are the variance identity for a single row and the
iteration of the stationary inequality, including the case of zero weights.

## Depends on

- [Stochastic matrix](../../../../../../Probability/markov-chains/stationary-laws-reversibility-and-absorption-in-finite-chains/kolmogorov-s-criterion-for-reversibility/stochastic-matrix.md)
- [Stationary distribution](../../../../../../Probability/markov-chains/stationary-laws-reversibility-and-absorption-in-finite-chains/kolmogorov-s-criterion-for-reversibility/is-stationary.md)
- [Weighted pairing](../../../../../../Probability/markov-chains/mixing-times-and-card-shuffling/mixing-time-bounds/weighted-pairing.md)

## Proof depends on

- [Sum formula for the weighted pairing](../../../../../../Probability/markov-chains/mixing-times-and-card-shuffling/mixing-time-bounds/weighted-pairing-eq-sum.md)

## Sources

- Derived here using the stationary distribution and weighted pairing conventions above.
  The [reversible case](../../../../../../Probability/markov-chains/mixing-times-and-card-shuffling/mixing-times-of-markov-chains/sum-mul-sq-mul-vec-le.md) assumes detailed balance.
