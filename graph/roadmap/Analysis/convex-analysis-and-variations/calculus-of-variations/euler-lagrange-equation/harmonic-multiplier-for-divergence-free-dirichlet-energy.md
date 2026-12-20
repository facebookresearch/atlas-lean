# A harmonic multiplier for the divergence constraint in Dirichlet energy

Consider a smooth real vector field $u:\Omega\to\mathbb R^n$ on an open set $\Omega\subset\mathbb R^n$. Its Dirichlet energy has density $\tfrac12\sum_{i,j}(\partial_j u_i)^2$. Impose $\operatorname{div}u=0$ at each point, using a scalar multiplier field $\lambda(x)$ rather than a constant. The augmented density is

$$\tfrac12\sum_{i,j}(\partial_j u_i)^2-\lambda\sum_i\partial_i u_i.$$

For a smooth pair $(u,\lambda)$ stationary under compactly supported interior variations of the two fields, the equations are

$$\Delta u=\nabla\lambda,\qquad \operatorname{div}u=0.$$

In particular the multiplier is harmonic: $\Delta\lambda=0$ in $\Omega$. Here $\Delta u$ is taken component by component. These are interior equations; the calculation prescribes no boundary values for either field.

## Depends on

- [Divergence of a vector field](../../../../Probability/stochastic-calculus/fokker-planck-equation/divergence.md): the scalar constraint is the sum of the diagonal entries of the Jacobian.
- [Partial derivative along a coordinate axis](../../../real-functions/multivariable-calculus/partial-and-directional-derivatives/partial-derivatives-and-symmetry-of-mixed-partia/partial-deriv.md): the energy sums squares of all coordinate derivatives, including the off-diagonal entries.
- [Is Harmonic On](../../../potential-theory/uniqueness-and-growth-of-harmonic-functions/amr22-problem3027/is-harmonic-on.md): harmonicity means that the sum of the pure second derivatives vanishes.
- [Test function on an open set](../../../partial-differential-equations/elliptic-equations/weak-solutions-of-elliptic-equations/is-test-function-on.md): the components of the vector-field variation and the independent scalar-multiplier variation are smooth functions with compact support in $\Omega$.

## Proof depends on

- [First variation and Euler–Lagrange equations on jet bundles](../../../../Physics/relativity-and-mathematical-physics/lagrangian-field-theory-on-jet-bundles/lagrangian-density-and-euler-lagrange-field-equations.md): use the first-order field equations in Cartesian coordinates: the derivative of the density in $\partial_j u_i$ is $\partial_j u_i-\lambda\delta_{ij}$, while variation of $\lambda$ returns the constraint.
- [Symmetry of mixed partial derivatives (Clairaut's theorem)](../../../real-functions/multivariable-calculus/partial-and-directional-derivatives/partial-derivatives-and-symmetry-of-mixed-partia/iterated-partial-deriv-commute.md): smoothness permits $\operatorname{div}(\Delta u)=\Delta(\operatorname{div}u)$; taking divergence of the vector equation therefore gives harmonicity.

## Sources

- Victor Ivrii, [*Partial Differential Equations*, APM346](https://www.math.toronto.edu/ivrii/PDE-textbook/PDE-textbook.pdf#page=324), snapshot of 7 June 2021 (PDF © 2026, read 11 December 2026), §10.4.4, worked Example 10.4.4, (10.4.27)–(10.4.29), pp. 314–315; the full Jacobian norm is specified in Example 10.4.2(a), (10.4.12), p. 312. The smooth classical setting follows Assumption 10.3.1, p. 307; the example gives no weak regularity or multiplier-existence theorem.
