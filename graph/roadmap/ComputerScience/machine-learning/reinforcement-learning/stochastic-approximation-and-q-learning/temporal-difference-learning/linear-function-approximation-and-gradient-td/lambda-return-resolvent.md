# The λ-return operator and its resolvent

Let $P$ be a stochastic matrix on a finite nonempty state space $S$, let
$g:S\times S\to\mathbb R$ be a bounded transition reward and put
$\bar g_i=\sum_j P_{ij}g(i,j)$. Fix $0\le\gamma<1$. Write $I=P^0$ for the identity and
$J^*=\sum_{k\ge0}\gamma^kP^k\bar g$ for the discounted value. For $J\in\mathbb R^S$ and
$0\le\lambda<1$, define the return by mixing the one-step and longer predictions:

$$
T^{(\lambda)}J=(1-\lambda)\sum_{m\ge0}\lambda^m
\left(\sum_{k=0}^{m}\gamma^kP^k\bar g+\gamma^{m+1}P^{m+1}J\right).
$$

Set $T^{(1)}J=J^*$. All these series converge absolutely, and for every
$0\le\lambda\le1$ the matrix $I-\gamma\lambda P$ is invertible and

$$
T^{(\lambda)}J-J=(I-\gamma\lambda P)^{-1}(\bar g+\gamma PJ-J).
$$

In particular $T^{(\lambda)}J^*=J^*$ throughout the interval and
$\lim_{\lambda\uparrow1}T^{(\lambda)}J=J^*$. At $\lambda=0$ the return is just
$\bar g+\gamma PJ$; zeroth powers here include $0^0=1$.

## Expansion

The series calculation splits into the reward weights and the bootstrap weights.
The limit at one needs control of the resolvent up to and including that endpoint.

## Depends on

- [Stochastic matrix](../../../../../../Probability/markov-chains/stationary-laws-reversibility-and-absorption-in-finite-chains/kolmogorov-s-criterion-for-reversibility/stochastic-matrix.md)
- [Underlying real matrix](../../../../../../Probability/markov-chains/mixing-times-and-card-shuffling/convergence-theorem-for-finite-markov-chains/to-matrix.md)

## Proof depends on

- [Stochastic matrix powers](../../../../../../Probability/markov-chains/mixing-times-and-card-shuffling/convergence-theorem-for-finite-markov-chains/pow.md)
- [Underlying matrix of a power](../../../../../../Probability/markov-chains/mixing-times-and-card-shuffling/convergence-theorem-for-finite-markov-chains/to-matrix-pow.md)
- [Invertibility for a discounted stochastic matrix](../../../../../../Probability/markov-chains/mixing-times-and-card-shuffling/convergence-theorem-for-finite-markov-chains/is-unit-one-sub-smul-of-mem-row-stochast.md)
- [Neumann series for a nonnegative matrix with row sums below one](../../../../../../Economics/general-equilibrium/leontief-input-output-model/has-sum-pow-of-row-sum-lt-one.md)

## Sources

- Derived here with the [on-policy prediction conventions](README.md#on-policy-prediction).
