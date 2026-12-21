# Reflected profiles for a Robin half-line wave

For $x>0$ consider $u_{tt}=4u_{xx}$ with initial displacement $u(x,0)=4\cos x$, initial velocity $u_t(x,0)=16\sin x$, and the Robin condition $u_x(0,t)+u(0,t)=0$ for $t\ne0$. A continuous wave profile for both signs of time is

$$u(x,t)=F(x+2t)+G(x-2t),$$

where the two functions are

$$ F(s)=\begin{cases}-2\cos s,&s\ge0,\\-6\sin s-2e^{-s},&s<0,\end{cases}\qquad G(s)=\begin{cases}6\cos s,&s\ge0,\\2\sin s+6e^{-s},&s<0.\end{cases} $$

Thus the initial profiles alone determine the field for $x>2|t|$. In $0<x<2t$ it is the negative-argument extension of $G$ that enters, while in $0<x<-2t$ it is that of $F$. The field is continuous across the separating characteristics and solves the wave equation classically in the open regions; global classical differentiability is not asserted.

## Depends on

- [Continuous map between topological spaces](../../../Topology/topological-spaces/continuous-map.md): the values of both one-variable profiles match at zero, which gives continuity across the two characteristic lines.

## Proof depends on

- [D'Alembert's formula for the wave equation on the line](d-alembert-s-formula.md): after the time rescaling $\tau=2t$, the whole-line formula gives two travelling profiles in the region reached only by the initial data. It does not impose the half-line boundary condition.
- [Chain rule for Jacobian matrices](../../real-functions/multivariable-calculus/jacobian-matrix/jacobian-matrix-comp.md): differentiate $F(x+2t)+G(x-2t)$ on either side of a characteristic. At the wall the two arguments are $2t$ and $-2t$, including in the undifferentiated terms.
- [Uniqueness for scalar linear equations through an integrating factor](../../ordinary-differential-equations/linear-systems-and-fundamental-matrices/eq-on-icc-of-has-deriv-within-at-linear.md): the Robin trace gives a scalar first-order linear equation for whichever negative-argument profile is missing. Its value at zero fixes the integration constant; the negative argument can be reversed to use an initial-value interval.

## Sources

- Victor Ivrii, [*Partial Differential Equations*](https://www.math.toronto.edu/ivrii/PDE-textbook/PDE-textbook.pdf#page=85), University of Toronto APM346, snapshot of 7 June 2021 (PDF © 2026, read 11 December 2026), §2.6.1, worked Example 2.6.8, printed p. 75, (2.6.35)–(2.6.41) and the two profile equations following (2.6.41); see also the positive-time formula and the figure on p. 76. The profile equations distinguish the arguments of the reflected terms.
