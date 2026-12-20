# Regression-adjusted parameter sample

Let $s\in\mathbb R^q$ be the observed summary and $(\phi_i,s_i)\in\mathbb R\times\mathbb R^q$ the simulated pairs for $i=1,\ldots,m$. Let $w_i$ be their nonnegative kernel weights and $\hat\beta\in\mathbb R^q$ the slope of a chosen local-linear fit at $s$ with those weights. The **regression-adjusted sample** consists of the weighted values $(\phi_i^*,w_i)$, where

$$
\phi_i^*=\phi_i-(s_i-s)^\top\hat\beta,\qquad i=1,\ldots,m.
$$

## Depends on

- [Kernel-weighted local-linear fit](weighted-fit.md)

## Proof depends on

None; this defines the adjusted sample.

## Sources

- M. A. Beaumont, W. Zhang and D. J. Balding, [*Approximate Bayesian computation in population genetics*](https://doi.org/10.1093/genetics/162.4.2025), *Genetics* **162** (2002), p. 2027, the definition of the adjusted values following equation (3) and their weights in equation (7).
