# Mixed spatial and time derivative data at a half-line wave endpoint

Let $c>0$. For the homogeneous wave equation $u_{tt}=c^2u_{xx}$ on $x>0$, $t>0$, write $u(x,t)=F(x+ct)+G(x-ct)$. With initial displacement $g(x)=u(x,0)$, normalize the additive constants in the profiles by $F(0)=G(0)=g(0)/2$, using their limits at the corner. For real constants $a,b$, prescribe $a u_x(0,t)+b u_t(0,t)=q(t)$. The profiles then obey

$$
 (a-bc)G'(-ct)+(a+bc)F'(ct)=q(t),\qquad t>0.
$$

When $a\ne bc$, this determines the derivative of $G$ on the negative half-line from the known positive profile $F$ and $q$; its value at zero fixes the integration constant.

Throughout, $u$ is $C^2$ in the open quadrant, and $u,u_x,u_t$ extend continuously to its closure. Initial and boundary data are traces in this sense; this includes the finite corner values used to normalize the profiles.

## Depends on

- [Partial derivative along a coordinate axis](../../../../real-functions/multivariable-calculus/partial-and-directional-derivatives/partial-derivatives-and-symmetry-of-mixed-partia/partial-deriv.md)
- [Fréchet derivative at a point](../../../../calculus-in-normed-spaces/frechet-derivatives/derivative-at-a-point.md)
- [Continuous map between topological spaces](../../../../../Topology/topological-spaces/continuous-map.md)

## Proof depends on

- [Characteristic profiles determined by initial data for a half-line wave](initial-data-determine-the-positive-characteristic-profiles.md): use the initial data to fix $F$ on positive arguments and the normalization at zero.
- [Chain rule for derivatives of functions of one variable over normed fields](../../../../calculus-in-normed-spaces/frechet-derivatives/chain-rule-holomorphic.md): the two time derivatives contribute factors $c$ and $-c$, whereas both space derivatives have coefficient one.
- [Fundamental theorem of calculus for absolutely continuous functions](../../../../../MeasureTheory/real-functions/absolutely-continuous-functions/fundamental-theorem-of-calculus/fundamental-theorem-of-calculus-for-absolutely-continuous-functions.md): the recovered derivative and initial value determine the profile.

## Sources

- Victor Ivrii, [*Partial Differential Equations*](https://www.math.toronto.edu/ivrii/PDE-textbook/PDE-textbook.pdf#page=77), University of Toronto APM346 textbook, snapshot of 7 June 2021 (PDF © 2026, read 11 December 2026), §2.6.1, Example 2.6.3, (2.6.18) and the profile equation in the following sentence, p. 70; Remark 2.6.1, p. 70, and (2.6.6)–(2.6.7), p. 68.
