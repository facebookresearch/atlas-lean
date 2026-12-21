# Transport with speed equal to time along parabolic characteristics

Consider real $C^1$ solutions on the whole $(x,t)$-plane of $u_t+t u_x=0$. The characteristics are the curves $x=s+t^2/2$ with $s\in\mathbb R$. The general solution is

$$
 u(x,t)=F\bigl(x-t^2/2\bigr),\qquad F\in C^1(\mathbb R).
$$

For prescribed initial values $u(x,0)=f(x)$ with $f\in C^1(\mathbb R)$ the unique solution is $u(x,t)=f(x-t^2/2)$.

## Depends on

- [Continuous differentiability on a set](../../../../calculus-in-normed-spaces/smooth-maps/continuous-differentiability-on-a-set.md)
- [Partial derivative along a coordinate axis](../../../../real-functions/multivariable-calculus/partial-and-directional-derivatives/partial-derivatives-and-symmetry-of-mixed-partia/partial-deriv.md)
- [Integral curves](../../../../../Geometry/differential-geometry/differentiable-manifolds/symplectic-and-contact-geometry/weinstein-conjecture/is-integral-curve.md): here a characteristic is the space-time curve $t\mapsto(x(t),t)$ with $x'(t)$ equal to the transport coefficient.

## Proof depends on

- [Derivative of a quadratic potential](../../../../../EarthScience/not-yet-classified/scalar-potentials/quadratic-has-deriv-at.md): the derivative of $s+t^2/2$ with respect to $t$ is $t$.
- [Chain rule for Jacobian matrices](../../../../real-functions/multivariable-calculus/jacobian-matrix/jacobian-matrix-comp.md): differentiation along the curve gives $u_t+t u_x$.
- [Zero derivative within a closed interval gives a constant function](../../../../ordinary-differential-equations/linear-systems-and-fundamental-matrices/eq-of-has-deriv-within-at-zero.md): the value stays equal to its value where this curve meets $t=0$.

## Sources

- Victor Ivrii, [*Partial Differential Equations*](https://www.math.toronto.edu/ivrii/PDE-textbook/PDE-textbook.pdf#page=38), University of Toronto APM346 textbook, snapshot of 7 June 2021 (PDF © 2026, read 11 December 2026), §2.1.1, (2.1.1)–(2.1.2), printed p. 27, and §2.1.3, Example 2.1.1, p. 28; the final comparison of initial lines in Example 2.1.2, p. 29.
