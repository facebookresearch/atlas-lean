# Time integration exchanges displacement and velocity data for a line wave

Let $c>0$ and $g\in C^2(\mathbb R;\mathbb R)$. On the whole line let $u$ solve $u_{tt}=c^2u_{xx}$ with displacement $g$ and zero velocity at $t=0$, and let $v$ solve the same equation with zero displacement and velocity $g$. For their classical Cauchy solutions and all real $x,t$ one has

$$v(x,t)=\int_0^t u(x,s)\,ds,\qquad u(x,t)=\partial_t v(x,t).$$

In these identities the lower integration limit is fixed at time zero. The conversion takes a sum of two translated profiles to a spatial interval integral:

$$u(x,t)=\tfrac12\big(g(x+ct)+g(x-ct)\big),\qquad v(x,t)=\frac1{2c}\int_{x-ct}^{x+ct}g(y)\,dy.$$

Both integrals are oriented when $t<0$.

## Depends on

- [Classical solution of the Cauchy problem for the wave equation on the line](classical-solution-of-the-wave-equation-on-the-line.md): the two solutions have different Cauchy data; their wave speeds agree.
- [Oriented interval integral](../../../MeasureTheory/integration/interval-circle-and-periodic-integrals/oriented-interval-integral.md): reversing endpoints negates the integral, including for negative time.

## Proof depends on

- [D'Alembert's formula for the wave equation on the line](d-alembert-s-formula.md): rescale the spatial variable by $x=cX$ to use the unit-speed formula and its uniqueness. With data $(g,0)$ it gives the displayed $u$, and with $(0,g)$ it gives the displayed $v$. To integrate $u$ in $s$, substitute $y=x+cs$ and $y=x-cs$ in the two halves. They give adjacent oriented integrals from $x-ct$ to $x$ and from $x$ to $x+ct$, with the same prefactor $1/(2c)$.
- [Derivative of an interval integral at the upper endpoint](../../real-functions/integration/derivative-of-an-interval-integral-at-the-upper-endpoint.md): with $x$ fixed the time primitive has derivative $u(x,t)$ by continuity. Equivalently, writing the spatial integral as the difference of values of a primitive, the two moving endpoints contribute $g(x+ct)/2$ and $g(x-ct)/2$.

## Sources

- Victor Ivrii, [*Partial Differential Equations*](https://www.math.toronto.edu/ivrii/PDE-textbook/PDE-textbook.pdf#page=59), snapshot of 7 June 2021 (PDF © 2026, read 11 December 2026), §2.3, Problems to Section 2.3, Problem 4(a)–(d), pp. 49–50. The conversion by a time primitive and its converse are posed as an exercise in this problem, including conversion of the translated-profile and interval-integral formulas. The general d’Alembert formula is (2.3.14), p. 47.
