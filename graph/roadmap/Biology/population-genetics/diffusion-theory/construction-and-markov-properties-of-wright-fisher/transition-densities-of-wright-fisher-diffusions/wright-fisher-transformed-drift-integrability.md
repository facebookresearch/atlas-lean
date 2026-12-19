# Drift integrability for the Wright–Fisher strong error theorem

**Lemma (Neuenkirch and Szpruch, Section 3.5, verification of Assumption 2.6).** Let $W$ be a standard Brownian motion and let $y(t)$ solve

$$dy(t)=(a-by(t))\,dt+\gamma\sqrt{y(t)(1-y(t))}\,dW(t)$$

from a fixed $y(0)\in(0,1)$. Assume $a,b,\gamma>0$, $2a/\gamma^2\ge 1$, and $2(b-a)/\gamma^2\ge 1$. Set $x(t)=2\arcsin\sqrt{y(t)}$ and let $f$ denote its drift on $(0,\pi)$:

$$f(u)=(a-\gamma^2/4)\cot(u/2)-(b-a-\gamma^2/4)\tan(u/2).$$

For every $T>0$ and $2\le p<4\min\{a,b-a\}/(3\gamma^2)$,

$$\sup_{0\le t\le T}\mathbb E[|f'(x(t))|^p]+\sup_{0\le t\le T}\mathbb E\!\left[\left|f'(x(t))f(x(t))+\frac{\gamma^2}{2}f''(x(t))\right|^p\right]<\infty.$$

Section 3.5 bounds $|f'(x(t))|$ by a constant times $1+y(t)^{-1}+(1-y(t))^{-1}$. It bounds the absolute value of the second expression inside the expectations by a constant times $1+y(t)^{-3/2}+(1-y(t))^{-3/2}$. After taking $p$th powers the required inverse-moment orders are $p$ and $3p/2$. The strict upper bound on $p$ puts both orders below both endpoint thresholds, which gives Assumption 2.6 for noise coefficient $\gamma$.

## Depends on

- [Unique strong solution of the Wright–Fisher stochastic differential equation](../../wright-fisher-diffusion-with-mutation/unique-strong-solution-of-the-wf-sde.md)

## Proof depends on

- [Uniform fixed-time inverse moments at the Wright–Fisher endpoints](wright-fisher-uniform-endpoint-inverse-moments.md)

## Sources

- A. Neuenkirch and L. Szpruch, *First order strong approximations of scalar SDEs defined in a domain*, Numer. Math. 128 (2014), 103–136, Section 2.3, Assumption 2.6; Section 3.5, the derivative bounds and the verification of Assumption 2.6 preceding Proposition 3.4 (arXiv v1, pp. 18–19). <https://doi.org/10.1007/s00211-014-0606-4> <https://arxiv.org/abs/1209.0390v1>
