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

## Depends on

- [Stochastic matrix](../../../../../../Probability/markov-chains/stationary-laws-reversibility-and-absorption-in-finite-chains/kolmogorov-s-criterion-for-reversibility/stochastic-matrix.md)
- [Stationary distribution](../../../../../../Probability/markov-chains/stationary-laws-reversibility-and-absorption-in-finite-chains/kolmogorov-s-criterion-for-reversibility/is-stationary.md)
- [Weighted pairing](../../../../../../Probability/markov-chains/mixing-times-and-card-shuffling/mixing-time-bounds/weighted-pairing.md)

## Proof depends on

- [Sum formula for the weighted pairing](../../../../../../Probability/markov-chains/mixing-times-and-card-shuffling/mixing-time-bounds/weighted-pairing-eq-sum.md): $\|v\|_D^2=\sum_i\pi_iv_i^2$.
- [Multiplying a finite sum by a constant](../../../../../../Algebra/big-operators/finite-sums-and-products-in-rings/mul-sum.md): constants factor out of finite sums, on either side (also Mathlib, `Finset.sum_mul`).
- Finite sums split over sums and differences of terms (Mathlib, `Finset.sum_add_distrib`, `Finset.sum_sub_distrib`).
- Two finite sums can be exchanged (Mathlib, `Finset.sum_comm`).
- Finite sums of nonnegative terms are nonnegative (Mathlib, `Finset.sum_nonneg`, `mul_nonneg`, `sq_nonneg`).
- The square of the square root of a nonnegative number is that number (Mathlib, `Real.sq_sqrt`), and the square root is monotone (Mathlib, `Real.sqrt_le_sqrt`).
- $P^0v=v$ and $P^{n+1}v=P(P^nv)$ (Mathlib, `pow_zero`, `Matrix.one_mulVec`, `pow_succ'`, `Matrix.mulVec_mulVec`).

## Expansion

- Formalize the stationary-norm identity and nonexpansiveness of a transition matrix.

## Sources

- Derived here using the stationary distribution and weighted pairing conventions above.
  The [reversible case](../../../../../../Probability/markov-chains/mixing-times-and-card-shuffling/mixing-times-of-markov-chains/sum-mul-sq-mul-vec-le.md) assumes detailed balance.
