# Linear growth along dilation characteristics

For $(x,t)\in\mathbb R^2$, let $u$ satisfy $u_t+x u_x=u$. The characteristics are $x=se^t$ for $s\in\mathbb R$, and the general real $C^1$ solution is

$$
 u(x,t)=e^t F(xe^{-t}),\qquad F\in C^1(\mathbb R).
$$

With initial values $u(x,0)=x^2$ on $\mathbb R$, this gives $u(x,t)=x^2e^{-t}$.

## Depends on

- [Continuous differentiability on a set](../../../../calculus-in-normed-spaces/smooth-maps/continuous-differentiability-on-a-set.md)
- [Partial derivative along a coordinate axis](../../../../real-functions/multivariable-calculus/partial-and-directional-derivatives/partial-derivatives-and-symmetry-of-mixed-partia/partial-deriv.md)
- [Integral curves](../../../../../Geometry/differential-geometry/differentiable-manifolds/symplectic-and-contact-geometry/weinstein-conjecture/is-integral-curve.md): here a characteristic is the space-time curve $t\mapsto(x(t),t)$ with $x'(t)$ equal to the transport coefficient.

## Proof depends on

- [Product rule for partial derivatives](../../../../../Probability/stochastic-calculus/fokker-planck-equation/pderiv-mul.md): differentiates the integrating factor times the transported solution.
- [Chain rule for Jacobian matrices](../../../../real-functions/multivariable-calculus/jacobian-matrix/jacobian-matrix-comp.md): on a characteristic, the value $v(t)=u(se^t,t)$ satisfies $v'=v$.
- [The complex exponential is holomorphic and equal to its own derivative](../../../../special-functions/elementary-transcendental-functions/exponentials-logarithms-and-powers/real-and-complex-exponential-functions/complex-exponential-derivative.md): both the characteristic and the transported amplitude are scalar multiples of $e^t$.
- [Uniqueness for scalar linear equations through an integrating factor](../../../../ordinary-differential-equations/linear-systems-and-fundamental-matrices/eq-on-icc-of-has-deriv-within-at-linear.md): the initial values of $x$ and $v$ fix the constants in these two scalar linear equations.

## Sources

- Victor Ivrii, [*Partial Differential Equations*](https://www.math.toronto.edu/ivrii/PDE-textbook/PDE-textbook.pdf#page=38), University of Toronto APM346 textbook, snapshot of 7 June 2021 (PDF © 2026, read 11 December 2026), §2.1.5, Definition 2.1.2(b) and Example 2.1.5, p. 30; §2.1.4, (2.1.6)–(2.1.7), p. 29.
