# Interior equation for an acceleration-dependent action

Let $q$ be stationary for a scalar acceleration action with smooth data: the derivative of $S[q+\varepsilon h]$ at zero vanishes for all admissible smooth directions $h$, including those supported in the open interval $(t_0,t_1)$. Then at each interior time

$$L_z-\frac{d}{dt}L_v+\frac{d^2}{dt^2}L_a=0.$$

The partial derivatives are evaluated at $(q(t),q'(t),q''(t),t)$ before taking the indicated time derivatives. The terminal cost does not enter this interior equation.

## Depends on

- [Scalar acceleration action with terminal cost](scalar-acceleration-action-with-terminal-cost.md)
- [Partial derivative on Euclidean coordinate space](../../../../../Probability/stochastic-calculus/fokker-planck-equation/pderiv.md)
- [Test function on an open set](../../../../partial-differential-equations/elliptic-equations/weak-solutions-of-elliptic-equations/is-test-function-on.md)

## Proof depends on

- [Parameter derivative of an integral under a dominated derivative](../../../../../MeasureTheory/integration/differentiation-under-the-integral-sign/parameter-derivative-of-an-integral-under-a-dominated-derivative.md)
- [Directional derivative from the gradient](../../../../real-functions/multivariable-calculus/gradient/has-deriv-at-line-of-has-fderiv-at.md)
- [Product rule in integral form](../../../../ordinary-differential-equations/linear-systems-and-fundamental-matrices/add-integral-mul-add-integral.md)
- [Integral of a derivative on an ordered interval](../../../../real-functions/integration/integral-of-a-derivative-on-an-ordered-interval.md)
- [Smooth cutoffs on `ℝⁿ`](../../../../../Probability/stochastic-calculus/fokker-planck-equation/exists-cutoff.md): a translated and rescaled smooth cutoff supported where the continuous residual has one strict sign detects a nonzero residual.

## Related topics

- [Euler–Lagrange equation](../euler-lagrange-equation.md): the scalar equation for an integrand depending on position and velocity but not acceleration.

## Sources

- Victor Ivrii, [*Partial Differential Equations*](https://www.math.toronto.edu/ivrii/PDE-textbook/PDE-textbook.pdf#page=316), University of Toronto APM346, snapshot of 7 June 2021 (PDF © 2026, read 11 December 2026), §10.2.5, (10.2.16)–(10.2.17), pp. 305–306, reduction by integration by parts; localized variation in §10.1.3, Lemma 10.1.1, p. 297.
