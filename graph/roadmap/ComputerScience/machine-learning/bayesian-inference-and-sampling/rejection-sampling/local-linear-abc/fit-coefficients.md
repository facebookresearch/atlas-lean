# Coefficients for an invertible weighted Gram matrix

Let $s\in\mathbb R^q$ be the observed summary and $(\phi_i,s_i)\in\mathbb R\times\mathbb R^q$ the simulated pairs for $i=1,\ldots,m$. Write $\phi=(\phi_1,\ldots,\phi_m)^\top$. Let $X$ be the matrix whose $i$th row is $(1,(s_i-s)^\top)$, and let $W$ be the diagonal matrix of the nonnegative kernel weights $w_i$ of the local-linear fit at $s$. If $X^\top W X$ is invertible, the fit has exactly one minimizing intercept and slope, given as a column by

$$
\begin{pmatrix}\hat\alpha\\ \hat\beta\end{pmatrix}
=(X^\top W X)^{-1}X^\top W\phi.
$$

## Depends on

- [Kernel-weighted local-linear fit](weighted-fit.md)

## Proof depends on

- [Positive definiteness of weighted Gram matrices](../../../../../Probability/linear-models-multivariate/weighted-means-and-scatter-matrices/pos-def-mul-diagonal-mul-transpose-iff.md)

## Mathlib references

- [Diagonal matrix of weights](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/Data/Matrix/Diagonal.lean#L50 "Matrix.diagonal")
- [Matrix acting on a vector](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/Data/Matrix/Mul.lean#L719 "Matrix.mulVec")
- [A nonsingular matrix has a left inverse](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/LinearAlgebra/Matrix/NonsingularInverse.lean#L215 "Matrix.nonsing_inv_mul")

## Sources

- M. A. Beaumont, W. Zhang and D. J. Balding, [*Approximate Bayesian computation in population genetics*](https://doi.org/10.1093/genetics/162.4.2025), *Genetics* **162** (2002), p. 2027, the design matrix after equation (3) and the solution of (4) in equation (6).
