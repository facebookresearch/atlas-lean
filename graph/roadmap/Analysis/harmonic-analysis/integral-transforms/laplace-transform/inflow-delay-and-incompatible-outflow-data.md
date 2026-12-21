# Inflow delay and incompatible outflow data for half-line transport

On the half-line $x>0$, take zero initial data $u(x,0)=0$ and prescribe the boundary signal $u(0,t)=\sin t$ for $t>0$. The direction of transport changes what these data mean.

For the damped equation $u_t+u_x+u=0$, applying the one-sided Laplace transform in time gives the profile

$$
 u(x,t)=
 \begin{cases}
 0,& 0\le t<x,\\
 e^{-x}\sin(t-x),& t\ge x.
 \end{cases}
$$

At fixed $x>0$ its transform at real $s>0$ is $e^{-(s+1)x}/(s^2+1)$. The two pieces agree at $t=x$; the differential equation here is understood classically on either side of that line, not as a claim that the profile is differentiable across it.

For the undamped equation with the opposite transport direction, $-u_t+u_x=0$, no $C^1$ solution on $x,t>0$ extends continuously to the closed quadrant minus the origin with $u(x,0)=0$ for $x>0$ and $u(0,t)=\sin t$ for $t>0$. Along $x+t=1$ it would have to connect the distinct values $u(1,0)=0$ and $u(0,1)=\sin 1$ while remaining constant.

## Depends on

- [Continuous differentiability on a set](../../../calculus-in-normed-spaces/smooth-maps/continuous-differentiability-on-a-set.md)
- [Partial derivative along a coordinate axis](../../../real-functions/multivariable-calculus/partial-and-directional-derivatives/partial-derivatives-and-symmetry-of-mixed-partia/partial-deriv.md): the derivatives are taken in the space and time coordinates of the open quadrant.
- [Laplace transform with a given value](has-laplace.md): the transform is in $t$ with $x$ fixed.
- [Continuous map between topological spaces](../../../../Topology/topological-spaces/continuous-map.md): the boundary values in the second problem are limits from inside the quadrant.

## Proof sketch

With $Y(x,s)$ denoting the time transform, the first calculation gives $Y_x=-(s+1)Y$ and $Y(0,s)=1/(s^2+1)$. Its solution factors as $e^{-x}e^{-sx}/(s^2+1)$. The factor $e^{-sx}$ delays the sine signal until $t=x$; the other exponential multiplies its amplitude. In the second problem, differentiating $q\mapsto u(q,1-q)$ for $0<q<1$ gives $u_x-u_t=0$. The mean value theorem on the closed segment forces its two endpoint values to agree, which contradicts the prescribed data.

## Proof depends on

- [The exponential path solves the linear growth equation](../../../ordinary-differential-equations/existence-and-uniqueness-of-solutions/maximal-solutions-and-global-existence/exponential-growth-path/exp-growth-path-has-deriv-at.md): at each fixed $s>0$ the spatial transform equation has exponential rate $-(s+1)$.
- [Directional derivative from the gradient](../../../real-functions/multivariable-calculus/gradient/has-deriv-at-line-of-has-fderiv-at.md): the derivative on the line segment uses the direction $(1,-1)$ in $(x,t)$ coordinates.
- [Mean value theorem for real functions](../../../real-functions/differential-calculus/mean-value-and-taylor-theorems/mean-value-theorem.md): applies with interior differentiability and continuous endpoint values.

## Expansion

Attach the one-sided delay identity used to invert the transformed sine signal in Example 6.5.2: equation (6.1) of §6.2.3, p. 302. A nonnegative time delay multiplies the transform by $e^{-as}$, not by $e^{as}$. Also attach the sine transform $\mathcal L[\sin t](s)=1/(s^2+1)$ for $s>0$ (Table 6.1, p. 295).

## Sources

- Jiří Lebl, *Notes on Diffy Qs: Differential Equations for Engineers*, edition 6, version 6.12 (December 11, 2026), [§6.5, Example 6.5.2, p. 322](https://www.jirka.org/diffyqs/diffyqs.pdf#page=322) and [the opposite-direction example and Figure 6.7, p. 323](https://www.jirka.org/diffyqs/diffyqs.pdf#page=323). The sine transform is in [Table 6.1, p. 295](https://www.jirka.org/diffyqs/diffyqs.pdf#page=295), and the time-delay identity is [§6.2.3, (6.1), p. 302](https://www.jirka.org/diffyqs/diffyqs.pdf#page=302).
