# Univariate invariance principle under strong mixing

Let $u_1,u_2,\ldots$ be real random variables on a common probability space satisfying [Phillips's Assumption 1](phillips-weak-dependence-conditions.md) in dimension one. Thus $\mathbb E u_t=0$ for each $t$, and for some $\beta>2$ and $\varepsilon>0$ the moment bound and the summability condition on the strong mixing coefficients $\alpha_m$ are

$$
\sup_{t\ge 1}\mathbb E|u_t|^{\beta+\varepsilon}<\infty,
\qquad \sum_{m=1}^\infty \alpha_m^{1-2/\beta}<\infty.
$$

Write $S_0=0$ and $S_j=\sum_{t=1}^j u_t$. The long-run variance $\sigma^2=\lim_{T\to\infty}T^{-1}\mathbb E S_T^2$ exists and belongs to $(0,\infty)$ by assumption. Take $\sigma>0$.

For positive integers $T$, the [step processes](../../../Probability/central-limit-theorems/martingale-functional-clt-in-the-skorokhod-space/skorokhod-step-process.md)

$$
X_T(r)=\frac{S_{\lfloor Tr\rfloor}}{\sigma\sqrt T},\qquad 0\le r\le 1,
$$

converge in distribution as $T\to\infty$ to [standard Brownian motion](../../../Probability/stochastic-calculus/construction-of-brownian-motion/construction-and-sample-paths-of-brownian-motion/d-dimensional-brownian-motion.md) started at zero on $[0,1]$. The laws are taken on the real Skorokhod space $D[0,1]$ with the $J_1$ topology, using the complete metric $d^\circ$.

## Depends on

- [Phillips's weak-dependence conditions on innovations](phillips-weak-dependence-conditions.md)
- [Normalized partial-sum step process](../../../Probability/central-limit-theorems/martingale-functional-clt-in-the-skorokhod-space/skorokhod-step-process.md)
- [Skorokhod space](../../../Probability/central-limit-theorems/martingale-functional-clt-in-the-skorokhod-space/skorokhod-space.md)
- [Complete Skorokhod metric](../../../Probability/convergence-of-measures/skorokhod-space/d-0-t-e-is-polish-for-polish-e.md)
- [Brownian motion in dimension one](../../../Probability/stochastic-calculus/construction-of-brownian-motion/construction-and-sample-paths-of-brownian-motion/d-dimensional-brownian-motion.md)

## Proof depends on

- [Measurability of the normalized partial-sum step process](../../../Probability/central-limit-theorems/martingale-functional-clt-in-the-skorokhod-space/measurable-skorokhod-step-process.md)
- [Weak convergence in the real Skorokhod space via tightness and finite-dimensional convergence](../../../Probability/infinite-divisibility-regular-variation/levy-processes-and-functional-limits/prokhorov-tightness-bridge-c-and-d.md)

## Expansion

Separate the strong-mixing estimates for tightness from the finite-dimensional limit theorem for the normalized sums. Both steps must allow the laws of the $u_t$ to vary with $t$. Phillips's scalar lemma points to a corollary for its proof; the estimates and their hypotheses need a direct source check.

## Sources

- P. C. B. Phillips, [*Understanding spurious regressions in econometrics*](http://korora.econ.yale.edu/phillips/pubs/art/a044.pdf), *Journal of Econometrics* 33 (1986), 311–340, Assumption 1, p. 313, and Appendix A.1, pp. 324–325, definition of the standardized process and Lemma A.1, here in dimension one. This is the source for the $\beta+\varepsilon$ moment and the path metric.
- P. C. B. Phillips, [*Time Series Regression with a Unit Root*](http://korora.econ.yale.edu/phillips/pubs/art/a047.pdf), *Econometrica* 55 (1987), 277–301, equations (4a)–(4b) and the choice of the uniform metric, p. 279, Assumption 2.1 and (5), p. 280, Lemma 2.2, p. 281, and its proof reference, p. 296. This scalar formulation uses a $\beta$ moment, not $\beta+\varepsilon$.
- P. C. B. Phillips, [*Asymptotic Expansions in Nonstationary Vector Autoregressions*](http://korora.econ.yale.edu/phillips/pubs/art/a048.pdf), *Econometric Theory* 3 (1987), 45–68, equations (3)–(4), p. 47, and Mathematical Appendix, proofs of Theorems 2.1 and 2.2, p. 64, for the use of scalar convergence in the modified Skorokhod metric.
- N. Herrndorf, *A functional central limit theorem for weakly dependent sequences of random variables*, *Annals of Probability* 12 (1984), 141–153, Corollary 1, p. 142, as cited by Phillips (not read; unverified).
