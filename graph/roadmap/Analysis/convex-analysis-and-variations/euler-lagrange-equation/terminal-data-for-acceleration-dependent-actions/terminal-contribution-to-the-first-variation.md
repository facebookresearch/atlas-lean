# Terminal contribution to the first variation

Let $h$ be a smooth variation of the curve in the scalar acceleration action, so that the first variation is the derivative of $S[q+\varepsilon h]$ at $\varepsilon=0$. After integration by parts, the contribution at the **right** endpoint is

$$\left[\left(L_v-\frac{d}{dt}L_a+M_z\right)h+\left(L_a+M_v\right)h'\right]_{t=t_1}.$$

Here the partial derivatives of $L$ are evaluated along $(q,q',q'',t)$ and those of $M$ at $(q(t_1),q'(t_1))$. The time derivative of $L_a$ differentiates the composed function along the curve. This is the terminal contribution, not the whole first variation.

## Depends on

- [Scalar acceleration action with terminal cost](scalar-acceleration-action-with-terminal-cost.md)
- [Partial derivative on Euclidean coordinate space](../../../../Probability/stochastic-calculus/fokker-planck-equation/pderiv.md)

## Proof depends on

- [Directional derivative from the gradient](../../../real-functions/multivariable-calculus/gradient/has-deriv-at-line-of-has-fderiv-at.md): differentiate the bulk integrand along the simultaneous position, velocity and acceleration variation, and the terminal cost along the terminal position and velocity variation.
- [Parameter derivative of an integral under a dominated derivative](../../../../MeasureTheory/integration/differentiation-under-the-integral-sign/parameter-derivative-of-an-integral-under-a-dominated-derivative.md): smooth data on the compact parameter and time rectangle bound the derivative for small variation parameter.
- [Product rule in integral form](../../../ordinary-differential-equations/linear-systems-and-fundamental-matrices/add-integral-mul-add-integral.md): integrate the term containing $h^{\prime}$ once and the term containing $h^{\prime\prime}$ twice; keep the upper endpoint contributions.
- [Integral of a derivative on an ordered interval](../../../real-functions/integration/integral-of-a-derivative-on-an-ordered-interval.md)

## Sources

- Victor Ivrii, [*Partial Differential Equations*](https://www.math.toronto.edu/ivrii/PDE-textbook/PDE-textbook.pdf#page=316), University of Toronto APM346, snapshot of 7 June 2021 (PDF © 2026, read 11 December 2026), §10.2.5, integrations by parts and (10.2.18) after (10.2.17), p. 306; first variation convention in §10.1.2, (10.1.5) and Definition 10.1.4, pp. 296–297.
- Pinned Mathlib: [intervalIntegral.integral_mul_deriv_eq_deriv_mul_of_hasDerivAt](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/MeasureTheory/Integral/IntervalIntegral/IntegrationByParts.lean#L110-L117 "intervalIntegral.integral_mul_deriv_eq_deriv_mul_of_hasDerivAt") supplies scalar integration by parts, not the variational statement.
