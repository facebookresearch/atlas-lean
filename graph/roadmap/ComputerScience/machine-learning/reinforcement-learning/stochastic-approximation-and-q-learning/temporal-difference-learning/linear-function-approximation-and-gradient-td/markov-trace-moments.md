# Mean and fluctuation bound for a Markov eligibility trace

Let $(i_t)_{t\ge0}$ be a finite-state Markov chain started from any law on the nonempty
set $S$, with irreducible aperiodic transition matrix $P$ and stationary distribution
$\pi$. Thus every state is reachable from every other, and for every $i$ the set
$\{n\ge1:(P^n)_{ii}>0\}$ has greatest common divisor one.
Set $D=\operatorname{diag}(\pi)$.

Take integers $d,p\ge0$, functions $f:S\to\mathbb R^d$ and
$u:S\times S\to\mathbb R^p$, and $0\le q<1$. Form the trace and observation

$$
z_t=\sum_{k=0}^t q^k f(i_{t-k}),\qquad Y_t=z_t u(i_t,i_{t+1})^\top.
$$

The term at $k=0$ has weight one even when $q=0$. Let $F,U$ have respective rows
$f(i)^\top$ and $\sum_j P_{ij}u(i,j)^\top$. Then, with $I$ the identity on $\mathbb R^S$,

$$
\lim_{t\to\infty}\mathbb E Y_t=M,\qquad M=F^\top D(I-qP)^{-1}U.
$$

There is a finite $C\ge0$ depending only on $P,\pi,f,u,q$ such that for every integer
$N\ge0$ and all deterministic real weights $w_0,\ldots,w_{N-1}$,

$$
\mathbb E\left\|\sum_{t=0}^{N-1}w_t(Y_t-M)\right\|_F^2
\le C\sum_{t=0}^{N-1}w_t^2,
$$

where the squared Frobenius norm is the sum of the squared entries. The centring
matrix is the same for all times, including during the initial transient.

## Expansion

The finite-chain inputs are primitivity from irreducibility and aperiodicity, and
geometric mixing from each starting state. Intermediate estimates concern the
conditional mean of a lagged product and a summable bound in the time separation
for the centred cross moments.

## Depends on

- [Finite-state Markov chain](../../../../../../Probability/markov-chains/stationary-laws-reversibility-and-absorption-in-finite-chains/finite-markov-chains/is-finite-markov-chain.md)
- [Irreducibility](../../../../../../Probability/markov-chains/stationary-laws-reversibility-and-absorption-in-finite-chains/kolmogorov-s-criterion-for-reversibility/is-irreducible.md)
- [Stationary distribution](../../../../../../Probability/markov-chains/stationary-laws-reversibility-and-absorption-in-finite-chains/kolmogorov-s-criterion-for-reversibility/is-stationary.md)

## Proof depends on

- [Finite chains satisfy the kernel Markov property](../../../../../../Probability/markov-chains/stationary-laws-reversibility-and-absorption-in-finite-chains/finite-markov-chains/to-is-markov-chain.md)
- [Bridge between finite-chain encodings](../../../../../../Probability/markov-chains/mixing-times-and-card-shuffling/convergence-theorem-for-finite-markov-chains/bridge-between-finite-chain-encodings.md)
- [Conditional Chapman–Kolmogorov formula for bounded functions](../../../../../../Probability/markov-chains/chapman-kolmogorov-equations/cond-exp-comp-eq-integral-pow.md)
- [Geometric convergence to stationarity](../../../../../../Probability/markov-chains/mixing-times-and-card-shuffling/convergence-theorem-for-finite-markov-chains/exists-tv-dist-pow-le.md)
- [Neumann series with row sums below one](../../../../../../Economics/general-equilibrium/leontief-input-output-model/has-sum-pow-of-row-sum-lt-one.md)

## Sources

- Derived here. The trace convention generalises the [on-policy prediction setup](README.md#on-policy-prediction).
