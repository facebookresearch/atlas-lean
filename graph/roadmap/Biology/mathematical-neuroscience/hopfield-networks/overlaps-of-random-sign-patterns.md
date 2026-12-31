# Overlaps of random sign patterns

Let $N\ge1$, $m\ge2$ and $1\le\ell\le m$ be integers, and let $x^{(1)},\dots,x^{(m)}\in\{-1,1\}^N$ be random patterns whose $mN$ coordinates are independent, each equal to $1$ or $-1$ with probability $1/2$. For $\nu\ne\mu$ let $G_{\nu\mu}=\sum_{j=1}^Nx^{(\nu)}_jx^{(\mu)}_j$ be the overlap of two patterns. Let $0<\theta\le1$. Then with probability at least

$$
1-\frac{\ell}{m-1}\Bigl(\frac{2}{\theta^2}+105\Bigr)-\ell^2\Bigl(\frac{32000}{\theta^4(m-1)^2}+2e^{-\theta^2N/8}\Bigr)
$$

the following three properties hold for all $\mu\in\{1,\dots,\ell\}$.

1. $\bigl|\sum_{\nu\ne\mu}G_{\nu\mu}^2-(m-1)N\bigr|\le\theta(m-1)N$.
2. $\sum_{\nu\ne\mu}G_{\nu\mu}^4\le4(m-1)N^2$. In particular $|G_{\nu\mu}|\le(4(m-1))^{1/4}N^{1/2}$ for every $\nu\ne\mu$.
3. $\bigl|\sum_{\nu\ne\mu,\mu'}G_{\nu\mu}G_{\nu\mu'}\bigr|\le\theta(m-1)N$ for every $\mu'\in\{1,\dots,\ell\}$ with $\mu'\ne\mu$.

In the sums $\nu$ runs over $\{1,\dots,m\}$. The bound says something only if $\ell/m$ is small.

## Depends on

None.

## Proof depends on

- [Chebyshev's inequality](../../../Probability/moments/variances-and-covariances/chebyshev-s-inequality/meas-ge-le-variance-div-sq.md)
- [Exponential moment of a Rademacher sum](../../../ComputerScience/machine-learning/generalization-bounds-and-concentration/rademacher-complexity/average-exp-sign-corr-le.md), for the tail of one overlap
- [Hölder's inequality for functions with values in $[0,\infty]$](../../../MeasureTheory/lp-spaces/h-lder-and-minkowski-inequalities-for-integrals/h-lder-s-inequality/lintegral-mul-le-lp-mul-lq.md), with both exponents $2$
- [Triangle inequality for the $L^p$ seminorm](../../../MeasureTheory/lp-spaces/triangle-inequality-for-lp-seminorms/e-lp-norm-add-le.md), for $p=4$
- [Markov's inequality](../../../Probability/stochastic-calculus/realized-quadratic-variation-from-predictable-qu/measure-ge-le-of-real-integral-div.md), for fourth powers

For property 3 the products $Z_\nu=G_{\nu\mu}G_{\nu\mu'}$ are independent once the patterns $\mu$ and $\mu'$ are given. Hölder's inequality bounds their fourth moment by the eighth moments of the overlaps, which are at most $105N^4$. The triangle inequality in $L^4$ then bounds the fourth moment of the centred products, and Markov's inequality for the fourth power of their sum gives the bound of the probability.

## Expansion

The statement and its proof are derived here; no further steps need pages.

## Sources

- The statement in this form and its proof are derived here.
