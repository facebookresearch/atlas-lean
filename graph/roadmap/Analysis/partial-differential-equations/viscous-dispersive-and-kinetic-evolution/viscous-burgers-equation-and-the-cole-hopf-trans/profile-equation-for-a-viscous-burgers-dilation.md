# Profile equation for a viscous Burgers dilation

Let $u_t+u u_x=u_{xx}$ and $u(x,t)=t^{-1/2}\phi(\xi)$ with $t>0$, $\xi=xt^{-1/2}$ and a twice continuously differentiable real profile. The reduced equation is

$$-\tfrac12(\xi\phi)' + \phi\phi'=\phi''.$$

For the zero-integration-constant branch chosen in the worked example, it becomes $\phi'=-\xi\phi/2+\phi^2/2$.

## Depends on

- [Partial derivative along a coordinate axis](../../../real-functions/multivariable-calculus/partial-derivatives-and-symmetry-of-mixed-partia/partial-deriv.md)
- [Real power of a real number](../../../special-functions/elementary-transcendental-functions/real-powers/rpow.md)

## Proof depends on

- [Scaling weights for the viscous Burgers equation](scaling-weights-for-the-viscous-burgers-equation.md): use the two matched weights in the fixed-dilation profile.
- [Chain rule for Jacobian matrices](../../../real-functions/multivariable-calculus/jacobian-matrix/jacobian-matrix-comp.md): differentiate at fixed space and at fixed time separately.
- [Product rule for partial derivatives](../../../../Probability/stochastic-calculus/fokker-planck-equation/pderiv-mul.md): at fixed space differentiate $t^{-1/2}\phi(xt^{-1/2})$ as a product; in the profile variable $(\phi^2/2)'=\phi\phi'$ gives the nonlinear term in the integrated equation.
- [Zero derivative within a closed interval gives a constant function](../../../ordinary-differential-equations/linear-systems-and-fundamental-matrices/eq-of-has-deriv-within-at-zero.md): the integrated expression is constant on intervals; the example selects zero.

## Sources

- Victor Ivrii, [*Partial Differential Equations*](https://www.math.toronto.edu/ivrii/PDE-textbook/PDE-textbook.pdf#page=127), University of Toronto APM346, snapshot of 7 June 2021 (PDF © 2026, read 11 December 2026), §3.B, Example 3.B.4, (3.B.7)–(3.B.9), p. 117, and its integration-constant convention continuing on p. 118.
- For the elementary derivative rules used in this reduction, see the pinned Mathlib [scalar product rule](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/Analysis/Calculus/Deriv/Mul.lean#L254-L256) and [constant real powers at positive arguments](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/Analysis/SpecialFunctions/Pow/Deriv.lean#L702-L704).
