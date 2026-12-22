# Forced linear transport along dilation characteristics

On the whole $(x,t)$-plane, consider $u_t+x u_x=xt$. Along a characteristic $x=se^t$ the spatial label is $s=xe^{-t}$. The general real $C^1$ solution is

$$
 u(x,t)=x(t-1)+F(xe^{-t}),\qquad F\in C^1(\mathbb R).
$$

For the initial condition $u(x,0)=0$ on $\mathbb R$, the solution is $u(x,t)=x(t-1+e^{-t})$.

## Depends on

- [Continuous differentiability on a set](../../../../calculus-in-normed-spaces/smooth-maps/continuous-differentiability-on-a-set.md)
- [Partial derivative along a coordinate axis](../../../../real-functions/multivariable-calculus/partial-and-directional-derivatives/partial-derivatives-and-symmetry-of-mixed-partia/partial-deriv.md)
- [Integral curves](../../../../../Geometry/differential-geometry/differentiable-manifolds/symplectic-and-contact-geometry/weinstein-conjecture/is-integral-curve.md): here a characteristic is the space-time curve $t\mapsto(x(t),t)$ with $x'(t)$ equal to the transport coefficient.

## Proof depends on

- [Chain rule for Jacobian matrices](../../../../real-functions/multivariable-calculus/jacobian-matrix/jacobian-matrix-comp.md): the derivative of $u(se^t,t)$ equals $ste^t$.
- [The complex exponential is holomorphic and equal to its own derivative](../../../../special-functions/elementary-transcendental-functions/exponentials-logarithms-and-powers/real-and-complex-exponential-functions/complex-exponential-derivative.md): restrict to real arguments to differentiate the dilation $se^t$.
- [Uniqueness for scalar linear equations through an integrating factor](../../../../ordinary-differential-equations/linear-systems-and-fundamental-matrices/eq-on-icc-of-has-deriv-within-at-linear.md): the scalar initial-value problem $x'=x$, $x(0)=s$, has only the stated characteristic.
- [Product rule for partial derivatives](../../../../../Probability/stochastic-calculus/fokker-planck-equation/pderiv-mul.md): $s(t-1)e^t$ is a primitive of $ste^t$.
- [Zero derivative within a closed interval gives a constant function](../../../../ordinary-differential-equations/linear-systems-and-fundamental-matrices/eq-of-has-deriv-within-at-zero.md): subtracting the primitive leaves a constant on each characteristic.

## Sources

- Victor Ivrii, [*Partial Differential Equations*](https://www.math.toronto.edu/ivrii/PDE-textbook/PDE-textbook.pdf#page=38), University of Toronto APM346 textbook, snapshot of 7 June 2021 (PDF © 2026, read 11 December 2026), §2.1.4, characteristic equations (2.1.6)–(2.1.7), p. 29, and Example 2.1.4, p. 30.
