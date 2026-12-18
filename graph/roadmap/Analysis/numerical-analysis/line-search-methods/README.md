# Line search methods

A line search method for minimising a smooth function iterates $x_{k+1} = x_k + \alpha_k d_k$ along a descent direction $d_k$ ($\nabla f(x_k)^\top d_k < 0$) with a step length $\alpha_k > 0$ chosen to give sufficient decrease (the Armijo condition) without being too short (the Wolfe curvature condition). Under these conditions the Zoutendijk condition $\sum_k (\nabla f(x_k)^\top d_k)^2 / \|d_k\|^2 < \infty$ holds; it is the summability argument behind the global convergence of steepest descent, quasi-Newton and nonlinear conjugate gradient methods.

- [Armijo sufficient decrease condition](armijo-condition.md)
- [Wolfe curvature condition](curvature-condition.md)
- [Standard Wolfe conditions](wolfe-conditions.md)
- [Strong Wolfe conditions](strong-wolfe-conditions.md)
- [Strong Wolfe steps are standard Wolfe steps](to-wolfe-conditions.md)
- [Zoutendijk condition](zoutendijk.md)

## Related topics

- [Nonlinear conjugate gradient methods](../nonlinear-conjugate-gradient-methods/README.md): their
  global convergence proofs combine the Zoutendijk condition with a bound on $\|d_k\|$.
- [Quasi-Newton methods](../quasi-newton-methods/README.md): Wolfe steps supply the curvature
  condition $s^\top y > 0$ that keeps BFGS positive definite.
- [Trust-region methods](../trust-region-methods/README.md): the other globalisation strategy, which
  controls the step length through the radius instead of a line search.
- [Gradient descent](../../convex-analysis-and-variations/convex-optimization-algorithms/gradient-descent/README.md): fixed-step gradient descent on smooth convex functions, the line-search
  method with $d_k = -\nabla f(x_k)$ and a constant step.

- [Clarke stationary point](is-clarke-stationary.md)

- [Critical point of the lower envelope](is-critical.md)

- [Critical points are Clarke stationary](is-clarke-stationary-2.md)

- [Critical point of the upper envelope](is-max-critical.md)

- [Critical points of the upper envelope are Clarke stationary](is-clarke-stationary-3.md)

- [Two-step ascent](is-two-step-ascent.md)

- [The two-step scheme strictly increases the objective](strict-mono.md)

- [Active indices of the upper envelope](active-max.md)

- [Active indices of the lower envelope](active-min.md)

- [Active indices of the minimization form](active-min-neg.md)

- [Clarke generalized directional derivative](clarke-dir-deriv.md)

- [Clarke generalized gradient](clarke-gradient.md)

- [Away from ties the upper envelope is smooth](cont-diff-at-lovo-max-of-active-max-eq.md)

- [Some index is active for the upper envelope](exists-mem-active-max.md)

- [Some index is active for the lower envelope](exists-mem-active-min.md)

- [Clarke stationarity through directional derivatives](is-clarke-stationary-iff.md)

- [Critical points of the two forms agree](is-critical-neg-iff.md)

- [The upper envelope is above every function](le-lovo-max.md)

- [Upper envelope](lovo-max.md)

- [Away from ties the upper envelope is the active function](lovo-max-eventually-eq-of-active-max-eq.md)

- [Improving an active function does not decrease the upper envelope](lovo-max-le-of-mem-active-max.md)

- [Strictly improving an active function strictly improves the upper envelope](lovo-max-lt-of-mem-active-max.md)

- [Lower envelope](lovo-min.md)

- [Armijo steps for an active function satisfy the sufficient-decrease test for the envelope](lovo-min-armijo.md)

- [The lower envelope is below every function](lovo-min-le.md)

- [Armijo steps along descent directions decrease the envelope](lovo-min-lt-of-armijo.md)

- [Strictly decreasing an active function strictly decreases the lower envelope](lovo-min-lt-of-mem-active-min.md)

- [Minimization form of the upper envelope](lovo-min-neg.md)

- [Active indices of the upper envelope maximize](mem-active-max-iff.md)

- [Active indices of the lower envelope minimize](mem-active-min-iff.md)
