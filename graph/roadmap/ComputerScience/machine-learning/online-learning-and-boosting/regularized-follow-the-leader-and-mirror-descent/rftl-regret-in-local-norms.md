# Regret of regularized follow-the-leader in local norms

Let $K\subseteq\mathbb R^d$ be nonempty, bounded, closed and convex. Let $R$ be a strongly convex,
smooth, twice differentiable regularizer on $K$. Run regularized follow-the-leader on the linearizations
of bounded convex losses $f_1,\ldots,f_T:K\to\mathbb R$ with $T\ge 1$ and constant step size $\eta>0$.
Assume that each $f_t$ has a subgradient at the decision $x_t$, and write $g_t$ for the gradient or
the chosen subgradient there.

For each round there is a Taylor remainder point on the segment from $x_t$ to $x_{t+1}$ for
$B_R(x_t\Vert x_{t+1})$. Use the local dual norm $\|\cdot\|_t^*$ at any such point.
For every comparator $u\in K$, the regret satisfies

$$
\sum_{t=1}^T\bigl(f_t(x_t)-f_t(u)\bigr)
\le 2\eta\sum_{t=1}^T\bigl(\|g_t\|_t^*\bigr)^2+\frac{R(u)-R(x_1)}{\eta}.
$$

Let $D_R$ be the relative diameter of $K$ and suppose that the run satisfies
$\|g_t\|_t^*\le G_R$ in every round. If $D_R>0$ and $G_R>0$ and $\eta=D_R/(G_R\sqrt{2T})$,
then for every $u\in K$

$$
\sum_{t=1}^T\bigl(f_t(x_t)-f_t(u)\bigr)\le 2D_RG_R\sqrt{2T}.
$$

If $D_R=0$ or $G_R=0$, the left side is at most $0$ for every $\eta>0$.

## Depends on

- [Online convex optimization protocol and projected online gradient descent](../online-convex-optimization-algorithms/online-convex-optimization-and-projected-ogd.md)
- [Regularized follow-the-leader on linearized losses](regularized-follow-the-leader-on-linearized-losses.md)
- [Is RFTLRun](../online-convex-optimization-algorithms/is-rftlrun.md)
- [Regularizer and relative diameter in online convex optimization](regularizer-and-relative-diameter.md)
- [Local norms for consecutive decisions](local-norms-for-consecutive-decisions.md)
- [Convex set](../../../../Geometry/convex-geometry/convex-set.md)
- [Closed set](../../../../Topology/topological-spaces/open-and-closed-sets/closed-set.md)
- [Gradient of a function on Euclidean coordinate space](../../../../Probability/stochastic-calculus/fokker-planck-equation/grad.md)
- [Subdifferential of a convex function](../../../../Analysis/convex-analysis-and-variations/optimality-conditions-duality-and-subdifferentials/subdifferential-calculus/convex-subdifferential.md)
- [Bregman divergence (prox-function) of a distance-generating function](../../../../Analysis/convex-analysis-and-variations/optimization-algorithms/mirror-descent/bregman.md)
- [Hessian matrix](../../../../Analysis/real-functions/multivariable-calculus/taylor-expansions-and-second-derivatives/hessian-matrix/hessian-matrix.md)
- [Positive definite matrix](../../../../LinearAlgebra/positive-definite-matrices/positive-definite-and-semidefinite-matrices/pos-def.md)
- [Inverse of a square matrix](../../../../LinearAlgebra/matrix-algebra/invertible-matrices/inv.md)

## Proof depends on

- [First-order condition for convexity](../../../../Analysis/convex-analysis-and-variations/optimality-conditions-duality-and-subdifferentials/first-order-conditions-for-convexity/add-fderiv-le-of-convex-on.md)
- [Be-the-leader: FTRL regret is at most regularizer range plus stability](../online-convex-optimization-algorithms/ftrl-be-the-leader-lemma.md)
- [Optimality criterion for convex problems](../../../../Analysis/convex-analysis-and-variations/optimality-conditions-duality-and-subdifferentials/first-order-conditions-for-convexity/is-min-on-iff-forall-fderiv-nonneg.md)
- [Taylor's theorem with the Lagrange remainder](../../../../Analysis/real-functions/differential-calculus/mean-value-and-taylor-theorems/taylor-theorem-with-lagrange-remainder.md)
- [Cauchy–Schwarz inequality for a positive semidefinite form](../../../../LinearAlgebra/positive-definite-matrices/determinant-inequalities/hadamard-s-inequality-and-determinant-bounds-for/dot-product-mul-vec-sq-le.md)

## Background

- [Zinkevich's regret bound for projected online gradient descent](../online-convex-optimization-algorithms/zinkevich-ogd-regret-bound.md)

## Sources

- E. Hazan, *Introduction to Online Convex Optimization*, second edition, [author’s text, arXiv:1909.05207v3 (2023)](https://arxiv.org/pdf/1909.05207v3), §§5.1–5.2, pp. 72–77, especially equation (5.1), Theorem 5.2 and its optimized bound, Lemmas 5.3–5.4 (the comparator term on p. 76), and equation (5.2).
