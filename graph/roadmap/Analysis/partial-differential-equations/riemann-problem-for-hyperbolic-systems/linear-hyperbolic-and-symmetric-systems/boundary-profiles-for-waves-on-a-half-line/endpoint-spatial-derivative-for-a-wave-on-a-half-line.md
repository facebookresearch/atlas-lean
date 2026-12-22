# Endpoint spatial derivative determines the missing profile of a half-line wave

Let $c>0$. For the homogeneous wave equation $u_{tt}=c^2u_{xx}$ on $x>0$, $t>0$, write $u(x,t)=F(x+ct)+G(x-ct)$. With initial displacement $g(x)=u(x,0)$, normalize the additive constants in the profiles by $F(0)=G(0)=g(0)/2$, using their limits at the corner. If $u_x(0,t)=q(t)$ is prescribed, continuity at the corner selects, for $s<0$,

$$
 G(s)=F(-s)-c\int_0^{-s/c}q(\tau)\,d\tau.
$$

In particular a zero endpoint derivative gives $G(s)=F(-s)$. With zero initial displacement and velocity, the solution vanishes for $x>ct$; for $0<x<ct$ it is $-c\int_0^{t-x/c}q(\tau)\,d\tau$.

Throughout, $u$ is $C^2$ in the open quadrant, and $u,u_x,u_t$ extend continuously to its closure. Initial and boundary data are traces in this sense; this includes the finite corner values used to normalize the profiles.

## Depends on

- [Partial derivative along a coordinate axis](../../../../real-functions/multivariable-calculus/partial-and-directional-derivatives/partial-derivatives-and-symmetry-of-mixed-partia/partial-deriv.md)
- [Continuous map between topological spaces](../../../../../Topology/topological-spaces/continuous-map.md)
- [Oriented interval integral](../../../../../MeasureTheory/integration/interval-circle-and-periodic-integrals/oriented-interval-integral.md)
- [Fréchet derivative at a point](../../../../calculus-in-normed-spaces/frechet-derivatives/derivative-at-a-point.md)

## Proof depends on

- [Characteristic profiles determined by initial data for a half-line wave](initial-data-determine-the-positive-characteristic-profiles.md): the normalized profiles agree at zero; the positive arguments are known from the initial data.
- [Chain rule for derivatives of functions of one variable over normed fields](../../../../calculus-in-normed-spaces/frechet-derivatives/chain-rule-holomorphic.md): at the endpoint the boundary equation is $F'(ct)+G'(-ct)=q(t)$.
- [Fundamental theorem of calculus for absolutely continuous functions](../../../../../MeasureTheory/real-functions/absolutely-continuous-functions/fundamental-theorem-of-calculus/fundamental-theorem-of-calculus-for-absolutely-continuous-functions.md): integrate in time and fix the constant by continuity at zero.

## Sources

- Victor Ivrii, [*Partial Differential Equations*](https://www.math.toronto.edu/ivrii/PDE-textbook/PDE-textbook.pdf#page=77), University of Toronto APM346 textbook, snapshot of 7 June 2021 (PDF © 2026, read 11 December 2026), §2.6.1, Example 2.6.2, (2.6.13), the integrated boundary relation preceding (2.6.14), and (2.6.16), p. 69; Remark 2.6.1, p. 70, fixes the integration constant.
