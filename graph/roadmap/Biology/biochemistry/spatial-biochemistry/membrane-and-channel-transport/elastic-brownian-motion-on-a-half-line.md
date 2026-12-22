# Elastic Brownian motion on a half-line

Let $x\ge0$, let $B$ be a [standard real Brownian motion](../../../../Analysis/complex-analysis/geometric-function-theory/loewner-equation/basic-objects-of-the-chordal-loewner-equation/is-standard-brownian-motion.md), let $R_t=|x+B_t|$ be the reflected Brownian motion on $[0,\infty)$ started at $x$ built from $B$, and let $L_t=\lim_{\varepsilon\downarrow0}\frac1{2\varepsilon}\int_0^t\mathbf 1_{\{R_s<\varepsilon\}}\,ds$ be its symmetric local time at $0$. Fix $\kappa>0$ and an [exponential](../../../../Probability/stochastic-processes/coalescence-and-consensus-limit-laws/exponential-law.md) random variable $\xi$ with parameter $\kappa$, [independent](../../../../Probability/foundations/independence-and-zero-one-laws/independent-events-and-random-variables/independence/independence-sigma-fields.md) of $B$. Let $\dagger$ be a cemetery point outside $[0,\infty)$.

The *elastic Brownian motion* with parameter $\kappa$ started at $x$ is the process $(Z_t)_{t\geq0}$ with values in $[0,\infty)\cup\{\dagger\}$ defined by

$$
Z_t=
\begin{cases}
R_t,&L_t\leq\xi,\\
\dagger,&L_t>\xi.
\end{cases}
$$

## Depends on

- [Standard real Brownian motion](../../../../Analysis/complex-analysis/geometric-function-theory/loewner-equation/basic-objects-of-the-chordal-loewner-equation/is-standard-brownian-motion.md)
- [Exponential Law](../../../../Probability/stochastic-processes/coalescence-and-consensus-limit-laws/exponential-law.md)
- [Independence of sigma-fields](../../../../Probability/foundations/independence-and-zero-one-laws/independent-events-and-random-variables/independence/independence-sigma-fields.md)

## Proof depends on

None.

## Sources

- A. Lejay, "The snapping out Brownian motion", *The Annals of Applied Probability* 26 (2016), 1727–1742, <https://doi.org/10.1214/15-AAP1131>. Edition used: the IMS electronic reprint of the published article, arXiv:1606.08230v1. Locator: Section 2, the definition of elastic Brownian motion.
