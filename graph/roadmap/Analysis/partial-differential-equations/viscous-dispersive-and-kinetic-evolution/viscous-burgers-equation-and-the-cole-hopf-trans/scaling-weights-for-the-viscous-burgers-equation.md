# Scaling weights for the viscous Burgers equation

In the unit-viscosity Burgers equation $u_t+u u_x=u_{xx}$ on the line, consider the rescaling $u_\lambda(x,t)=\lambda^\beta u(\lambda x,\lambda^\alpha t)$ for $\lambda>0$. Making all three differential terms scale with the same power requires $\alpha=2$ and $\beta=1$. A solution fixed by these dilations has the form $u(x,t)=t^{-1/2}\phi(xt^{-1/2})$ at positive times.

## Depends on

- [Space-time point](../../riemann-problem-for-hyperbolic-systems/scalar-conservation-laws-and-entropy-solutions/spacetime-point.md)
- [Real power of a real number](../../../special-functions/elementary-transcendental-functions/real-powers/rpow.md)
- [Partial derivative along a coordinate axis](../../../real-functions/multivariable-calculus/partial-derivatives-and-symmetry-of-mixed-partia/partial-deriv.md)

## Proof depends on

- [Chain rule for Jacobian matrices](../../../real-functions/multivariable-calculus/jacobian-matrix/jacobian-matrix-comp.md): apply the chain rule to compare the time, transport and diffusion terms; the nonlinear product contributes two copies of the amplitude factor.

## Sources

- Victor Ivrii, [*Partial Differential Equations*](https://www.math.toronto.edu/ivrii/PDE-textbook/PDE-textbook.pdf#page=127), University of Toronto APM346, snapshot of 7 June 2021 (PDF © 2026, read 11 December 2026), §3.B, Example 3.B.4, (3.B.7), the stated values of the two exponents and reference to the profile (3.B.3), pp. 116–117.
- For the elementary derivative rules used in this reduction, see the pinned Mathlib [scalar product rule](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/Analysis/Calculus/Deriv/Mul.lean#L254-L256) and [constant real powers at positive arguments](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/Analysis/SpecialFunctions/Pow/Deriv.lean#L702-L704).
