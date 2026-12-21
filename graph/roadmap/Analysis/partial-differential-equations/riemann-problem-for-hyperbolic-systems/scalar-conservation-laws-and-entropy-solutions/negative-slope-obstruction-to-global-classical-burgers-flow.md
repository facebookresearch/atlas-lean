# Decreasing initial velocities obstruct global classical Burgers flow

Let $g\in C^1(\mathbb R)$ be not nondecreasing. There is no $u\in C^1([0,\infty)\times\mathbb R)$ satisfying $u_t+u\,u_x=0$ on $(0,\infty)\times\mathbb R$ and $u(0,\cdot)=g$.

## Depends on

- [Burgers flux](../../../../Physics/fluid-mechanics/compressible-flow-and-shock-waves/scalar-shocks-jump-relations-for-one-dimensional/burgers-flux.md): the flux of the classical equation.
- [Space-time point](spacetime-point.md)
- [Fréchet derivative at a point](../../../calculus-in-normed-spaces/frechet-derivatives/derivative-at-a-point.md)
- [Continuous differentiability on a set](../../../calculus-in-normed-spaces/smooth-maps/continuous-differentiability-on-a-set.md)
- [Partial derivative along a coordinate axis](../../../real-functions/multivariable-calculus/partial-and-directional-derivatives/partial-derivatives-and-symmetry-of-mixed-partia/partial-deriv.md)

## Proof depends on

- [Chain rule for Jacobian matrices](../../../real-functions/multivariable-calculus/jacobian-matrix/jacobian-matrix-comp.md)
- [Initial-label map for the inviscid Burgers equation](initial-label-map-for-inviscid-burgers.md): the straight characteristic through each initial position.
- [Reconstruction along classical Burgers characteristics](reconstruction-along-classical-burgers-characteristics.md)
- [Mean value theorem for real functions](../../../real-functions/differential-calculus/mean-value-and-taylor-theorems/mean-value-theorem.md): decreasing values give a negative derivative somewhere. At such a label $a$, $1+t g'(a)$ vanishes at a positive time. Differentiating the characteristic identity in the label would then give $0=g'(a)$ for a classical solution.

## Sources

- Victor Ivrii, [*Partial Differential Equations*](https://www.math.toronto.edu/ivrii/PDE-textbook/PDE-textbook.pdf#page=41), University of Toronto APM346, snapshot of 7 June 2021 (PDF © 2026, read 11 December 2026), §2.1.6, Example 2.1.7, pp. 31–32, (2.1.8) and the positive-time breakdown conclusion after (2.1.9).
