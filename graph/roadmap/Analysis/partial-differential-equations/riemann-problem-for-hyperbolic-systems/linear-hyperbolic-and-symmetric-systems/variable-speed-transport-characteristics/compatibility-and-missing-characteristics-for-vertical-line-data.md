# Compatibility and loss of uniqueness for transport data on a vertical line

For the equation $u_t+t u_x=0$ on $\mathbb R^2$, suppose the data are prescribed on $x=0$ by $u(0,t)=g(t)$ for all $t\in\mathbb R$. A classical solution must have

$$
 u(x,t)=F(x-t^2/2),\qquad g(t)=F(-t^2/2)
$$

for a $C^1$ function $F$. In particular, if $g(t)\ne g(-t)$ for some $t$, there is no such solution. Even when the data are compatible with a solution, they do not determine it on $x>t^2/2$: the characteristics there do not meet the data line.

## Depends on

- [Continuous differentiability on a set](../../../../calculus-in-normed-spaces/smooth-maps/continuous-differentiability-on-a-set.md)
- [Partial derivative along a coordinate axis](../../../../real-functions/multivariable-calculus/partial-and-directional-derivatives/partial-derivatives-and-symmetry-of-mixed-partia/partial-deriv.md)
- [Integral curves](../../../../../Geometry/differential-geometry/differentiable-manifolds/symplectic-and-contact-geometry/weinstein-conjecture/is-integral-curve.md): here a characteristic is the space-time curve $t\mapsto(x(t),t)$ with $x'(t)$ equal to the transport coefficient.

## Proof depends on

- [Transport with speed equal to time along parabolic characteristics](transport-along-parabolic-characteristics.md): the two points $(0,t)$ and $(0,-t)$ lie on the same characteristic, and the labels of characteristics meeting the line are all nonpositive.

## Sources

- Victor Ivrii, [*Partial Differential Equations*](https://www.math.toronto.edu/ivrii/PDE-textbook/PDE-textbook.pdf#page=38), University of Toronto APM346 textbook, snapshot of 7 June 2021 (PDF © 2026, read 11 December 2026), §2.1.3, Example 2.1.2(a)–(b), pp. 28–29, with the general solution of Example 2.1.1, p. 28.
