# Three-dimensional waves with radial cosine data

For the unit-speed wave equation $u_{tt}=\Delta u$ on $\mathbb R^3$, let $r=|x|$ and put $S(r)=\sin(r)/r$ for $r>0$, $S(0)=1$. With initial displacement $\cos r$ and zero velocity, the classical solution at every real time $t$ is

$$u(x,t)=\cos r\cos t-S(r)\,t\sin t.$$

With zero displacement and initial velocity $\cos r$ it is instead

$$u(x,t)=\cos r\sin t+S(r)(t\cos t-\sin t).$$

In particular, the center values are $\cos t-t\sin t$ and $t\cos t$, respectively.

## Depends on

- [Classical wave Cauchy problem in Euclidean space](classical-wave-cauchy-problem.md): the equation is classical also at the spatial origin; the Laplacian differentiates in space only.

## Proof depends on

- [Finite speed of propagation and domain of dependence for the wave equation](../finite-speed-of-propagation-for-wave-equation.md): the difference of two classical solutions with the same data vanishes by applying the cone theorem at each positive time, and to the time-reversed difference at negative times. Rotating a solution leaves both the equation and these data unchanged; uniqueness therefore makes it radial.
- [D'Alembert's formula for the wave equation on the line](../../../wave-equation-on-the-line/d-alembert-s-formula.md): write $u(x,t)=U(r,t)$ and set $w(r,t)=rU(r,t)$, extended oddly to the signed radius. For $r>0$, the radial Laplacian is $U_{rr}+2U_r/r$, so $w_{tt}=w_{rr}$. For cosine displacement the line formula averages $(r+t)\cos(r+t)$ and $(r-t)\cos(r-t)$. For cosine velocity it gives $\frac12\int_{r-t}^{r+t}s\cos s\,ds$, with oriented endpoints even for $t<0$.
- [Integral of a derivative on an ordered interval](../../../../real-functions/integration/integral-of-a-derivative-on-an-ordered-interval.md): use the primitive $s\sin s+\cos s$ in the velocity formula. The sine and cosine addition formulas then give the two displayed expressions on division by $r$. Conversely they supply classical solutions everywhere: both $\cos r$ and $S(r)$ have convergent power series in $r^2=x_1^2+x_2^2+x_3^2$, so the spatial origin is smooth. The equation, established for $r>0$, extends there by continuity, and evaluation at $t=0$ of the formulas and their time derivatives gives the prescribed data.

## Sources

- Victor Ivrii, [*Partial Differential Equations*](https://www.math.toronto.edu/ivrii/PDE-textbook/PDE-textbook.pdf#page=304), University of Toronto APM346, snapshot of 7 June 2021 (PDF © 2026, read 11 December 2026). Solving these two Cauchy problems is posed as an exercise in Chapter 9, Problem 1(k,l), printed p. 294. The problem and its radial reduction hint begin on p. 293; the cone uniqueness used to justify symmetry is §9.2, Theorem 9.2.3, p. 292.
