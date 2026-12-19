# Uniform fixed-time inverse moments at the Wright–Fisher endpoints

**Lemma (Neuenkirch and Szpruch, Section 3.5, inverse-moment bounds before Proposition 3.4).** Let $W$ be a standard Brownian motion and let $y(t)$ be the Wright–Fisher solution started from a fixed $y(0)\in(0,1)$:

$$dy(t)=(a-by(t))\,dt+\gamma\sqrt{y(t)(1-y(t))}\,dW(t).$$

Assume $a,b,\gamma>0$, $2a/\gamma^2\ge 1$, and $2(b-a)/\gamma^2\ge 1$. For every $T>0$ and $0\le r<2a/\gamma^2$,

$$\sup_{0\le t\le T}\mathbb E[y(t)^{-r}]<\infty.$$

For every $T>0$ and $0\le s<2(b-a)/\gamma^2$,

$$\sup_{0\le t\le T}\mathbb E[(1-y(t))^{-s}]<\infty.$$

Section 3.5 obtains these estimates from the transition series in Theorem 4.1 of its reference [15], with uniform convergence of the transition series for $t\ge t_0>0$; the bound near $t=0$ needs separate control for the fixed interior start. The supremum is outside the expectation: the bounds concern the moments at individual times, uniformly over the time interval.

## Depends on

- [Unique strong solution of the Wright–Fisher stochastic differential equation](../../wright-fisher-diffusion-with-mutation/unique-strong-solution-of-the-wf-sde.md)

## Proof depends on

- [Jacobi series of the Wright–Fisher transition density with mutation](jacobi-series-of-the-mutation-transition-density.md)

## Sources

- A. Neuenkirch and L. Szpruch, *First order strong approximations of scalar SDEs defined in a domain*, Numer. Math. 128 (2014), 103–136, Section 3.5, equation (35) and the two inverse-moment estimates preceding Proposition 3.4 (arXiv v1, pp. 18–19). <https://doi.org/10.1007/s00211-014-0606-4> <https://arxiv.org/abs/1209.0390v1>
