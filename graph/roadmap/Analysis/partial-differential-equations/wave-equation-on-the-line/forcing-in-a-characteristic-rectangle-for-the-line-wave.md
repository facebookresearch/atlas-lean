# A forced line wave with data on two characteristic rays

Let $c>0$. In the wedge $x>c|t|$ prescribe the equation $u_{tt}-c^2u_{xx}=f(x,t)$ and the traces $u(-ct,t)=g(t)$ for $t\le0$ and $u(ct,t)=h(t)$ for $t\ge0$. Assume real $C^1$ forcing up to the edges and real $C^2$ ray data up to the vertex, with $g(0)=h(0)$. For $\xi=x+ct$, $\eta=x-ct$, define

$$F(s,r)=f\!\left(\frac{s+r}{2},\frac{s-r}{2c}\right).$$

The unique solution continuous on the closed wedge and $C^2$ in its interior is

$$u(x,t)=h\!\left(\frac{\xi}{2c}\right)+g\!\left(-\frac{\eta}{2c}\right)-g(0)-\frac1{4c^2}\int_0^\xi\int_0^\eta F(s,r)\,dr\,ds.$$

The integration variables here are characteristic coordinates. The rectangle reaches the two characteristic edges, not an initial time slice.

## Depends on

- [Continuous differentiability on a set](../../calculus-in-normed-spaces/smooth-maps/continuous-differentiability-on-a-set.md)

## Proof depends on

- [Chain rule for Jacobian matrices](../../real-functions/multivariable-calculus/jacobian-matrix/jacobian-matrix-comp.md)
- [Derivative of an interval integral at the upper endpoint](../../real-functions/integration/derivative-of-an-interval-integral-at-the-upper-endpoint.md)
- [Parameter derivative of a fixed-interval integral](../../../MeasureTheory/integration/differentiation-under-the-integral-sign/parameter-derivative-of-a-fixed-interval-integral.md)
- [Integral of a derivative on an ordered interval](../../real-functions/integration/integral-of-a-derivative-on-an-ordered-interval.md)

## Expansion

A good expansion links:

- a page for the wave operator in characteristic coordinates: for $v\in C^2$ and $V(\xi,\eta)=v\big(\frac{\xi+\eta}2,\frac{\xi-\eta}{2c}\big)$, $v_{tt}-c^2v_{xx}=-4c^2V_{\xi\eta}$;
- a page for the symmetry of the second partial derivatives of a $C^2$ function of two variables (Schwarz's theorem);
- a page for the regularity of $I(\xi,\eta)=\int_0^\xi\int_0^\eta F(s,r)\,dr\,ds$ when $F$ is continuous on $[0,\infty)^2$ and $C^1$ inside with first derivatives extending continuously: $I$ is continuous on $[0,\infty)^2$, $C^2$ on $(0,\infty)^2$, and $I_{\xi\eta}=F$;
- a page for the uniqueness step: a function continuous on $[0,\infty)^2$ and $C^2$ on $(0,\infty)^2$, with $E_{\xi\eta}=0$ and $E=0$ on both edges, is zero;
- [Fubini's theorem for iterated integrals](../../../MeasureTheory/integration/product-measures-and-iterated-integrals/iterated-integrals/integral-integral-swap.md) and the [Mean value theorem for real functions](../../real-functions/differential-calculus/mean-value-and-taylor-theorems/mean-value-theorem.md).

## Sources

- Victor Ivrii, [*Partial Differential Equations*](https://www.math.toronto.edu/ivrii/PDE-textbook/PDE-textbook.pdf#page=69), snapshot of 7 June 2021 (PDF © 2026, read 11 December 2026), §2.4, Problems to Section 2.4, Problem 2, p. 59, for the setting: the forced equation in the wedge $x>c|t|$ with values prescribed on its two characteristic rays; and Proposition 2.4.1, (2.4.1)–(2.4.2), p. 53, for the characteristic coordinates $\xi=x+ct$, $\eta=x-ct$. The main result is derived here.
