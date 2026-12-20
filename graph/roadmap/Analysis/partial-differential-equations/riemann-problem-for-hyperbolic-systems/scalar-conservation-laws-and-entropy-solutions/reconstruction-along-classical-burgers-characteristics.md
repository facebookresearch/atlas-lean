# Reconstruction along classical Burgers characteristics

Let $T\in(0,\infty]$, $g\in C^1(\mathbb R)$, and $u\in C^1([0,T)\times\mathbb R)$ satisfy $u_t+u\,u_x=0$ on $(0,T)\times\mathbb R$ and $u(0,\cdot)=g$. Then $u(t,a+t\,g(a))=g(a)$ for every $a\in\mathbb R$ and $0\le t<T$. Consequently $u(t,x)=g(x-t\,u(t,x))$ on $[0,T)\times\mathbb R$.

## Depends on

- [Burgers flux](../../../../Physics/fluid-mechanics/compressible-flow-and-shock-waves/scalar-shocks-jump-relations-for-one-dimensional/burgers-flux.md): the flux of the classical equation.
- [Initial-label map for the inviscid Burgers equation](initial-label-map-for-inviscid-burgers.md)
- [Space-time point](spacetime-point.md)
- [Continuous differentiability on a set](../../../calculus-in-normed-spaces/smooth-maps/continuous-differentiability-on-a-set.md)
- [Partial derivative along a coordinate axis](../../../real-functions/multivariable-calculus/partial-and-directional-derivatives/partial-derivatives-and-symmetry-of-mixed-partia/partial-deriv.md)

## Proof depends on

- [Vanishing solutions of scalar linear equations](../../../ordinary-differential-equations/linear-systems-and-fundamental-matrices/eq-zero-of-has-deriv-at-eq-mul.md)
- [Chain rule for Jacobian matrices](../../../real-functions/multivariable-calculus/jacobian-matrix/jacobian-matrix-comp.md)
- [Zero derivative within a closed interval gives a constant function](../../../ordinary-differential-equations/linear-systems-and-fundamental-matrices/eq-of-has-deriv-within-at-zero.md)

## Sources

- Victor Ivrii, [*Partial Differential Equations*](https://www.math.toronto.edu/ivrii/PDE-textbook/PDE-textbook.pdf#page=41), University of Toronto APM346, snapshot of 7 June 2021 (PDF © 2026, read 11 December 2026), §2.1.6, Example 2.1.7, pp. 31–32, characteristic equations and the implicit reconstruction (2.1.8)–(2.1.9).
