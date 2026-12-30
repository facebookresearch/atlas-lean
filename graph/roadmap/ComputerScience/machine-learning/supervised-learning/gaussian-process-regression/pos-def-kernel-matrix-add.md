# Regularized kernel matrices are positive definite

Let $k$ be a kernel and $x = (x_j)_{j \in \nu}$ a family of training inputs whose kernel matrix $K = K(x, x)$ is positive semidefinite, and let $\sigma^2 > 0$. Then $K + \sigma^2 I$ is positive definite (Rasmussen and Williams 2006, Section 2.2). In particular the marginal law $N(0, K + \sigma^2 I)$ of the targets has a density and its log determinant is finite.

## Remarks

In general, if $m$ is an arbitrary index type, $R$ is a partially ordered star-ring with order-preserving left addition, and $A, B \in M_m(R)$ are Hermitian matrices such that $A$ has nonnegative quadratic form on finitely supported vectors ($v^* A v \ge 0$ for every finitely supported $v$) and $B$ has strictly positive quadratic form on nonzero finitely supported vectors ($v^* B v > 0$ for every nonzero finitely supported $v$), then $A + B$ is positive definite (Hermitian with strictly positive quadratic form on nonzero finitely supported vectors).

## Sources

- Mathlib, [`Matrix.PosDef.posSemidef_add`](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/LinearAlgebra/Matrix/PosDef.lean#L265 "Matrix.PosDef.posSemidef_add"), for the remark.
