# Local norms for consecutive decisions

Let $R$ be a regularizer on $K\subseteq\mathbb R^d$ and let $x_t,x_{t+1}\in K$ be two consecutive decisions.
Write $B_R(x\Vert y)=R(x)-R(y)-\nabla R(y)^\top(x-y)$ for the Bregman divergence, with base point $y$.
Choose a point $z_t$ on the segment from $x_t$ to $x_{t+1}$ satisfying

$$
2B_R(x_t\Vert x_{t+1})=(x_t-x_{t+1})^\top \nabla^2 R(z_t)(x_t-x_{t+1}).
$$

Such a point exists: the segment lies in $K$ by convexity, and Taylor's theorem with the Lagrange
remainder applies to $R$ restricted to it. If the decisions coincide, the segment consists of their
common value. For the chosen point, put
$H_t=\nabla^2 R(z_t)$. The local norm and its dual, for $v,g\in\mathbb R^d$, are

$$
\|v\|_t=\sqrt{v^\top H_t v},\qquad
\|g\|_t^*=\sqrt{g^\top H_t^{-1}g}.
$$

## Depends on

- [Regularizer and relative diameter in online convex optimization](regularizer-and-relative-diameter.md)
- [Gradient of a function on Euclidean coordinate space](../../../../Probability/stochastic-calculus/fokker-planck-equation/grad.md)
- [Hessian matrix](../../../../Analysis/real-functions/multivariable-calculus/taylor-expansions-and-second-derivatives/hessian-matrix/hessian-matrix.md)
- [Positive definite matrix](../../../../LinearAlgebra/positive-definite-matrices/positive-definite-and-semidefinite-matrices/pos-def.md)
- [Inverse of a square matrix](../../../../LinearAlgebra/matrix-algebra/invertible-matrices/inv.md)
- [Bregman divergence (prox-function) of a distance-generating function](../../../../Analysis/convex-analysis-and-variations/optimization-algorithms/mirror-descent/bregman.md)

## Proof depends on

- [Taylor's theorem with the Lagrange remainder](../../../../Analysis/real-functions/differential-calculus/mean-value-and-taylor-theorems/taylor-theorem-with-lagrange-remainder.md)

## Sources

- E. Hazan, *Introduction to Online Convex Optimization*, second edition, [author’s text, arXiv:1909.05207v3 (2023)](https://arxiv.org/pdf/1909.05207v3), §5.1, pp. 72–73, matrix norms, the convention following Definition 5.1 and the Taylor expansion giving the point on the segment.
