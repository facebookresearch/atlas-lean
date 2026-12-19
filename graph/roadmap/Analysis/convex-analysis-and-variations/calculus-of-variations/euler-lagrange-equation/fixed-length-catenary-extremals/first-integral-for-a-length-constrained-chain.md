# First integral for a length-constrained chain

Suppose a real $C^2$ chain graph $y$ on $[0,b]$ with $b>0$, fixed endpoint heights and fixed length is a constrained extremum of $E[y]=g\int_0^b y\sqrt{1+y'^2}\,dx$, with $g>0$. Here a constrained extremum is a local minimum or maximum among graphs with those endpoints and that length. Assume regularity of the constraint: the first variation of the length is nonzero in some smooth direction with fixed endpoints. There are real constants $\lambda$ and $a$ such that

$$\frac{y(x)-\lambda}{\sqrt{1+y'(x)^2}}=a,\qquad 0<x<b.$$

Here $\lambda$ is the multiplier after division by $g$; $a$ is the conserved quantity of the autonomous integrand $(y-\lambda)\sqrt{1+y'^2}$, not the horizontal distance between the anchors.

## Depends on

- [Energy and length of a hanging chain graph](energy-and-length-of-a-hanging-chain-graph.md)

## Proof depends on

- [Variational extremum](../is-variational-extremum.md): stationarity of the augmented action means vanishing first variation against compactly supported smooth variations in the interior; it does not say this augmented action is minimized.
- [Partial derivative of the Lagrangian in position](../lagrangian-partial-x.md)
- [Partial derivative of the Lagrangian in velocity](../lagrangian-partial-v.md)
- [Parameter derivative of a fixed-interval integral](../../../../../MeasureTheory/integration/differentiation-under-the-integral-sign/parameter-derivative-of-a-fixed-interval-integral.md): for fixed smooth endpoint-preserving directions $h,k$, both functionals on $y+sh+tk$ are continuously differentiable in $(s,t)$ by differentiating their smooth parameter dependence on the compact interval.
- [Implicit function theorem](../../../../real-functions/multivariable-calculus/inverse-and-implicit-functions/implicit-function-theorem.md): independently justifies the regular multiplier rule by solving the scalar length constraint in a direction with nonzero length variation.
- [Euler–Lagrange equation](../euler-lagrange-equation.md): apply the interior equation to the stationary augmented integrand $J(y,v)=(y-\lambda)\sqrt{1+v^2}$. For the stated interval graph, extend it outside each endpoint by its quadratic Taylor polynomial there; this gives a $C^2$ function on the line without changing the action on the interval or its interior variations. The derivative of $J-y'J_v$ along the curve is $y'(J_y-\frac{d}{dx}J_v)=0$.
- [Zero derivative within a closed interval gives a constant function](../../../../ordinary-differential-equations/linear-systems-and-fundamental-matrices/eq-of-has-deriv-within-at-zero.md): apply the constancy criterion on compact subintervals of $(0,b)$ to $J-y'J_v=(y-\lambda)/\sqrt{1+(y')^2}$.

## Sources

- Victor Ivrii, [*Partial Differential Equations*](https://www.math.toronto.edu/ivrii/PDE-textbook/PDE-textbook.pdf#page=315), University of Toronto APM346, snapshot of 7 June 2021 (PDF © 2026, read 11 December 2026), §10.2.3, (10.2.12)–(10.2.13), Remark 10.2.4 and Example 10.2.2, pp. 304–305; §10.1.3, Theorem 10.1.2 and Remark 10.1.4(c)–(d), (10.1.9), (10.1.11)–(10.1.12), p. 298. Ivrii states the regular multiplier rule here; the two-parameter implicit-function argument is an independent justification.
