# Elastic Brownian motion on a half-line

Let $B$ be a [standard real Brownian motion](../../../../Analysis/complex-analysis/geometric-function-theory/loewner-equation/basic-objects-of-the-chordal-loewner-equation/is-standard-brownian-motion.md), let $(R_t)_{t\geq0}$ be a reflected Brownian motion on $[0,\infty)$ built from $B$, and let $(L_t)_{t\geq0}$ be its symmetric local time at $0$. Fix $\kappa>0$ and an [exponential](../../../../Probability/stochastic-processes/coalescence-and-consensus-limit-laws/exponential-law.md) random variable $\xi$ with parameter $\kappa$, [independent](../../../../Probability/foundations/independent-events-and-random-variables/independence/independence-sigma-fields.md) of $B$. Let $\dagger$ be a cemetery point outside $[0,\infty)$.

The *elastic Brownian motion* with parameter $\kappa$ is the process $(Z_t)_{t\geq0}$ with values in $[0,\infty)\cup\{\dagger\}$ defined by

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
- [Independence of sigma-fields](../../../../Probability/foundations/independent-events-and-random-variables/independence/independence-sigma-fields.md)

## Proof depends on

None.

## Expansion

- Define reflected Brownian motion on $[0,\infty)$ built from a Brownian motion $B$ (Lejay, Section 2).
- Define the symmetric local time at $0$ of a reflected Brownian motion (Lejay, Section 2).

## Sources

- A. Lejay, "The snapping out Brownian motion", *The Annals of Applied Probability* 26 (2016), 1727–1742, <https://doi.org/10.1214/15-AAP1131>. Edition used: the IMS electronic reprint of the published article, arXiv:1606.08230v1. Locator: Section 2, the definition of elastic Brownian motion.
