# Robin endpoint data give a first-order equation for the half-line wave profile

Let $c>0$. For the homogeneous wave equation $u_{tt}=c^2u_{xx}$ on $x>0$, $t>0$, write $u(x,t)=F(x+ct)+G(x-ct)$. With initial displacement $g(x)=u(x,0)$, normalize the additive constants in the profiles by $F(0)=G(0)=g(0)/2$, using their limits at the corner. Suppose the boundary condition is $u_x(0,t)+\sigma u(0,t)=q(t)$ with $\sigma\in\mathbb R$. Then

$$
 G'(-ct)+\sigma G(-ct)+F'(ct)+\sigma F(ct)=q(t),\qquad t>0.
$$

Thus the first-order linear equation for $G$ on negative arguments has known forcing from $q$ and the positive profile $F$, and its initial value is $G(0)=g(0)/2$.

Throughout, $u$ is $C^2$ in the open quadrant, and $u,u_x,u_t$ extend continuously to its closure. Initial and boundary data are traces in this sense; this includes the finite corner values used to normalize the profiles.

## Depends on

- [Partial derivative along a coordinate axis](../../../../real-functions/multivariable-calculus/partial-and-directional-derivatives/partial-derivatives-and-symmetry-of-mixed-partia/partial-deriv.md)
- [Fréchet derivative at a point](../../../../calculus-in-normed-spaces/frechet-derivatives/derivative-at-a-point.md)
- [Continuous map between topological spaces](../../../../../Topology/topological-spaces/continuous-map.md)

## Proof depends on

- [Characteristic profiles determined by initial data for a half-line wave](initial-data-determine-the-positive-characteristic-profiles.md): the initial traces give the known positive profile and endpoint value.
- [Chain rule for derivatives of functions of one variable over normed fields](../../../../calculus-in-normed-spaces/frechet-derivatives/chain-rule-holomorphic.md): evaluate the spatial derivative of the two traveling profiles at the endpoint.
- [Duhamel's formula (variation of constants)](../../../../ordinary-differential-equations/duhamel-variation-of-constants.md): the resulting scalar linear equation with prescribed endpoint value fixes the negative part of the profile.

## Sources

- Victor Ivrii, [*Partial Differential Equations*](https://www.math.toronto.edu/ivrii/PDE-textbook/PDE-textbook.pdf#page=77), University of Toronto APM346 textbook, snapshot of 7 June 2021 (PDF © 2026, read 11 December 2026), §2.6.1, Example 2.6.4, (2.6.19), the profile identity immediately before (2.6.20), and the initial value following (2.6.20), p. 70; (2.6.6)–(2.6.7), p. 68.
