# Mass-scaled profile for linear Airy evolution

Let $\phi:\mathbb R\to\mathbb R$ be three times differentiable. Suppose $u(x,t)=t^{-1/3}\phi(\xi)$, with $\xi=xt^{-1/3}$, solves $u_t=u_{xxx}$ on the line for $t>0$. This choice gives the spatial dilation and the amplitude the same weight. Then the profile satisfies

$$\phi'''=-\tfrac13(\xi\phi)'.$$

There is a constant $C$ with $\phi^{\prime\prime}+\xi\phi/3=C$ on $\mathbb R$; Example 3.B.2 uses $C=0$.

## Depends on

- [Space-time point](../riemann-problem-for-hyperbolic-systems/scalar-conservation-laws-and-entropy-solutions/spacetime-point.md)
- [Real power of a real number](../../special-functions/elementary-transcendental-functions/exponentials-logarithms-and-powers/real-powers/rpow.md)
- [Partial derivative along a coordinate axis](../../real-functions/multivariable-calculus/partial-and-directional-derivatives/partial-derivatives-and-symmetry-of-mixed-partia/partial-deriv.md)

## Proof depends on

- [Chain rule for Jacobian matrices](../../real-functions/multivariable-calculus/jacobian-matrix/jacobian-matrix-comp.md): differentiate the amplitude and similarity variable at fixed $x$, and take three spatial derivatives at fixed $t$.
- [Product rule for partial derivatives](../../../Probability/stochastic-calculus/fokker-planck-equation/pderiv-mul.md): differentiating the amplitude times the profile in time gives the two terms proportional to $\phi$ and $\xi\phi'$, whose sum is $(\xi\phi)'$.
- [Zero derivative within a closed interval gives a constant function](../../ordinary-differential-equations/linear-systems-and-fundamental-matrices/eq-of-has-deriv-within-at-zero.md): integrate the derivative identity on intervals before selecting the zero integration constant.

## Sources

- Victor Ivrii, [*Partial Differential Equations*](https://www.math.toronto.edu/ivrii/PDE-textbook/PDE-textbook.pdf#page=127), University of Toronto APM346, snapshot of 7 June 2021 (PDF © 2026, read 11 December 2026), §3.B, Example 3.B.2, (3.B.6) and the two profile equations immediately following it, p. 117, with the dilation convention introduced in Example 3.B.1 on p. 116.
- For the elementary derivative rules used in this reduction, see the pinned Mathlib [scalar product rule](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/Analysis/Calculus/Deriv/Mul.lean#L254-L256) and [constant real powers at positive arguments](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/Analysis/SpecialFunctions/Pow/Deriv.lean#L702-L704).
