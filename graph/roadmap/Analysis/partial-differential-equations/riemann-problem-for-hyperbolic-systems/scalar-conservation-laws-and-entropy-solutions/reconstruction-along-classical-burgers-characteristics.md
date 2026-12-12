# Reconstruction along classical Burgers characteristics

Consider a classical solution of $u_t+u\,u_x=0$ with continuously differentiable initial velocity $g(x)=u(0,x)$ on the line. Along a characteristic from the label $a$, the velocity stays equal to $g(a)$ and the position is $x=a+t\,g(a)$. Thus, wherever the label is locally determined as a differentiable function of $(t,x)$, the reconstructed velocity is $u(t,x)=g(a)$. Equivalently it satisfies

$$u(t,x)=g(x-t\,u(t,x)).$$

The nondegeneracy condition for recovering the label by the implicit function theorem is $1+t g'(a)\ne0$.

## Depends on

- [Burgers flux](../../../../Physics/fluid-mechanics/scalar-shocks-jump-relations-for-one-dimensional/burgers-flux.md): the flux of the classical equation.
- [Initial-label map for the inviscid Burgers equation](initial-label-map-for-inviscid-burgers.md)
- [Space-time point](spacetime-point.md)
- [Continuous differentiability on a set](../../../calculus-in-normed-spaces/smooth-maps/continuous-differentiability-on-a-set.md)
- [Partial derivative along a coordinate axis](../../../real-functions/multivariable-calculus/partial-derivatives-and-symmetry-of-mixed-partia/partial-deriv.md)

## Proof depends on

- [Chain rule for Jacobian matrices](../../../real-functions/multivariable-calculus/jacobian-matrix/jacobian-matrix-comp.md)
- [Zero derivative within a closed interval gives a constant function](../../../ordinary-differential-equations/linear-systems-and-fundamental-matrices/eq-of-has-deriv-within-at-zero.md)
- [Implicit function theorem](../../../real-functions/multivariable-calculus/implicit-function-theorem.md): apply it to $a+t g(a)-x=0$ for $C^1$ initial data near the label, since the derivative in $a$ is $1+t g'(a)$.

## Sources

- Victor Ivrii, [*Partial Differential Equations*](https://www.math.toronto.edu/ivrii/PDE-textbook/PDE-textbook.pdf#page=41), University of Toronto APM346, snapshot of 7 June 2021 (PDF © 2026, read 11 December 2026), §2.1.6, Example 2.1.7, pp. 31–32, characteristic equations and the implicit reconstruction (2.1.8)–(2.1.9).
