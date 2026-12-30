# Convergence to the stationary law of the Wright–Fisher diffusion with mutation

Let $\theta_1,\theta_2>0$, $\theta=\theta_1+\theta_2$ and $x\in[0,1]$.
Let $X$ be the neutral Wright–Fisher diffusion on $[0,1]$ started at $x$,
with no selection. Its two-way mutation generator acts on twice continuously
differentiable functions $f:\mathbb R\to\mathbb R$ by

$$Lf(y)=\tfrac12 y(1-y)f''(y)+\tfrac12(\theta_1-\theta y)f'(y),\qquad y\in[0,1].$$

Write $K_t(x,\cdot)$ for the law of $X_t$ and $\mathbb E_x$ for expectation
from $x$. The law $\pi=\mathrm{Beta}(\theta_1,\theta_2)$ is stationary:
$\int_{[0,1]} K_t(x,\cdot)\,\pi(dx)=\pi$ for every $t\ge0$.
From every starting point, including both endpoints, $K_t(x,\cdot)$
converges weakly to $\pi$. That is, for every continuous $f:[0,1]\to\mathbb R$,

$$\lim_{t\to\infty}\mathbb E_x[f(X_t)]=\int_{[0,1]}f(y)\,\pi(dy).$$

Let $R_n$ be the degree-$n$ shifted Jacobi polynomial with positive leading
coefficient in the orthonormal family for $\pi$, with $R_0=1$. For every
integer $n\ge0$ and every $t\ge0$,

$$\mathbb E_x[R_n(X_t)]=e^{-\lambda_n t}R_n(x),\qquad
\lambda_n=\tfrac12 n(n-1+\theta).$$

For each integer $n\ge1$, the difference between the raw moment and its
stationary value is a finite sum:

$$\mathbb E_x[X_t^n]-\int_{[0,1]}y^n\,\pi(dy)
=\sum_{k=1}^n c_{n,k}(x)e^{-\lambda_k t},\qquad
c_{n,k}(x)=R_k(x)\int_{[0,1]}y^n R_k(y)\,\pi(dy).$$

For every $n\ge1$, the rate $\lambda_1=\theta/2$ occurs exactly when
$x\ne\theta_1/\theta$. For $c_{1,1}(x)$, see the
[mean formula for the mutation transition kernel](../construction-and-markov-properties-of-wright-fisher/construction-of-the-neutral-wright-fisher-diffus/mutation-wf-transition-kernel-and-canonical-path.md).
In general the slowest rate present is $\lambda_j$ for the least
$j\in\{1,\ldots,n\}$ with $c_{n,j}(x)\ne0$. If all coefficients vanish,
the moment equals its stationary value for every $t\ge0$.

The sources below are cited only for the model and its conventions.
Stationarity, weak convergence, the decay of the Jacobi modes and the
moment expansion with its coefficients are derived here, as are the criteria
for when $\lambda_1$ occurs and which rate is slowest.

## Depends on

- [Wright–Fisher generator with two-way mutation](mutation-generator.md)
- [Mutation Wright–Fisher transition kernel and canonical path measure](../construction-and-markov-properties-of-wright-fisher/construction-of-the-neutral-wright-fisher-diffus/mutation-wf-transition-kernel-and-canonical-path.md)
- [Continuous modification of the mutation diffusion](../construction-and-markov-properties-of-wright-fisher/construction-of-the-neutral-wright-fisher-diffus/fourth-moment-increment-bound-and-continuous-mod.md)
- [Beta density as Wright's stationary density](beta-pdfreal-eq-wright-density.md)
- [Orthonormal normalization of shifted Jacobi polynomials](../construction-and-markov-properties-of-wright-fisher/transition-densities-of-wright-fisher-diffusions/jacobi-and-gegenbauer-polynomials-on-0-1.md)

## Proof depends on

- [Mutation realization solves the mutation martingale problem](../construction-and-markov-properties-of-wright-fisher/neutral-wright-fisher-martingale-problem/mutation-realization-solves-the-mutation-marting.md)
- [Jacobi eigenbasis of the Wright–Fisher generator with mutation](jacobi-eigenbasis-with-mutation.md)
- [Integrals of conditional expectations over conditioning events](../../../../Probability/foundations/conditional-expectation-and-conditioning/conditional-expectation/conditional-expectation-given-a-sigma-field/set-integral-cond-exp.md)
- [Fubini's theorem for iterated integrals](../../../../MeasureTheory/integration/product-measures-and-iterated-integrals/iterated-integrals/integral-integral-swap.md)
- [Derivative of an interval integral at the upper endpoint](../../../../Analysis/real-functions/integration/derivative-of-an-interval-integral-at-the-upper-endpoint.md)
- [Uniqueness for scalar linear equations](../../../../Analysis/ordinary-differential-equations/linear-systems-and-fundamental-matrices/eq-on-icc-of-has-deriv-within-at-linear.md)
- [Mixed moments of the beta law](../../../../Probability/distributions/continuous/beta-laws-and-order-statistics/beta-distribution/integral-pow-mul-one-sub-pow-beta-measur.md)
- [Recurrence of the beta function in the first argument](../../../../Probability/distributions/continuous/beta-laws-and-order-statistics/beta-distribution/beta-add-one-left.md)
- [Integrals against a measure composed with a kernel](../../../../MeasureTheory/optimal-transport/wasserstein-distances/integral-bind.md)
- [Compactly supported measures are determined by their moments](../../../../Analysis/harmonic-analysis/integral-transforms/moment-problem-for-compactly-supported-measures/ext-of-forall-integral-pow-eq-of-compl-i.md)
- [Weierstrass approximation theorem on the unit interval](../construction-and-markov-properties-of-wright-fisher/wright-fisher-semigroup-and-moment-duality/dense-polynomial-functions.md)

## Expansion

- **Source check.** Find precise references for stationarity, weak convergence
  from every starting point, eigenfunction decay, the moment coefficients
  and the slowest rate, including when $\lambda_1$ occurs. A candidate for
  the transition density expansion is Griffiths and Spanò (2010), equations
  (1.3)–(1.4). The [Jacobi eigenbasis page](jacobi-eigenbasis-with-mutation.md)
  cites the same work. Match the mutation parameters to the drift
  $\tfrac12(\theta_1-\theta y)$ before using the expansion.

## Sources

- R. C. Griffiths, A transition density expansion for a multi-allele diffusion model, *Adv. Appl. Probab.* 11 (1979), 310–325 (transition density expansion).
- S. N. Ethier and T. G. Kurtz, *Markov Processes: Characterization and Convergence*, Wiley (1986), <https://doi.org/10.1002/9780470316658>, Chapter 10.
