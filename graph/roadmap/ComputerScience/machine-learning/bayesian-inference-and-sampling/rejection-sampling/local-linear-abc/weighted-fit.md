# Kernel-weighted local-linear fit

Let $s\in\mathbb R^q$ be an observed summary vector. For $i=1,\ldots,m$, let $\phi_i\in\mathbb R$ be a simulated parameter and $s_i\in\mathbb R^q$ its simulated summary. Given a nonnegative weighting kernel $K_\delta$ on distances at tolerance $\delta>0$, put $w_i=K_\delta(\lVert s_i-s\rVert_2)$. A **local-linear fit at $s$** is any intercept and slope $(\hat\alpha,\hat\beta)\in\mathbb R\times\mathbb R^q$ attaining the minimum

$$
\min_{a\in\mathbb R,\ b\in\mathbb R^q}
\sum_{i=1}^m w_i\bigl(\phi_i-a-(s_i-s)^\top b\bigr)^2.
$$

## Depends on

Euclidean distance and scalar products of summary vectors, finite sums, and minimization over all intercepts and slopes.

## Proof depends on

None; this defines a fit.

## Mathlib references

- [Euclidean summary space](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/Analysis/InnerProductSpace/PiL2.lean#L113 "EuclideanSpace")
- [Scalar product of two coordinate vectors](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/Data/Matrix/Mul.lean#L76 "dotProduct")
- [Minimum on a set](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/Order/Filter/Extr.lean#L112 "IsMinOn")

## Sources

- M. A. Beaumont, W. Zhang and D. J. Balding, [*Approximate Bayesian computation in population genetics*](https://doi.org/10.1093/genetics/162.4.2025), *Genetics* **162** (2002), pp. 2026–2027, “Regression adjustment and weighting” and equation (4).
