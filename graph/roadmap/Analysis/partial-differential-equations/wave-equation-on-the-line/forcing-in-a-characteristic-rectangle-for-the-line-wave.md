# A forced line wave with data on two characteristic rays

Let $c>0$. In the wedge $x>c|t|$ prescribe the equation $u_{tt}-c^2u_{xx}=f(x,t)$ and the traces $u(-ct,t)=g(t)$ for $t\le0$ and $u(ct,t)=h(t)$ for $t\ge0$. Assume real $C^1$ forcing up to the edges and real $C^2$ ray data up to the vertex, with $g(0)=h(0)$. For $\xi=x+ct$, $\eta=x-ct$, define

$$F(s,r)=f\!\left(\frac{s+r}{2},\frac{s-r}{2c}\right).$$

The unique solution continuous on the closed wedge and $C^2$ in its interior is

$$u(x,t)=h\!\left(\frac{\xi}{2c}\right)+g\!\left(-\frac{\eta}{2c}\right)-g(0)-\frac1{4c^2}\int_0^\xi\int_0^\eta F(s,r)\,dr\,ds.$$

The integration variables here are characteristic coordinates. The rectangle reaches the two characteristic edges, not an initial time slice.

## Depends on

- [Continuous differentiability on a set](../../calculus-in-normed-spaces/smooth-maps/continuous-differentiability-on-a-set.md): the stated smoothness ensures classical derivatives inside the wedge; continuity supplies both traces.

## Proof depends on

- [Chain rule for Jacobian matrices](../../real-functions/multivariable-calculus/jacobian-matrix/jacobian-matrix-comp.md): write $u(x,t)=W(\xi,\eta)$. Then $\partial_t=c(\partial_\xi-\partial_\eta)$ and $\partial_x=\partial_\xi+\partial_\eta$, so the wave equation is $W_{\xi\eta}=-F/(4c^2)$ since mixed derivatives commute. On $\eta=0$ the physical time is $\xi/(2c)$; on $\xi=0$ it is $-\eta/(2c)$.
- [Derivative of an interval integral at the upper endpoint](../../real-functions/integration/derivative-of-an-interval-integral-at-the-upper-endpoint.md): the mixed derivative of the double integral is $F$ by differentiation at its two upper limits. The integral vanishes on each edge, so the two data and their common corner value give the required traces.
- [Parameter derivative of a fixed-interval integral](../../../MeasureTheory/integration/differentiation-under-the-integral-sign/parameter-derivative-of-a-fixed-interval-integral.md): $F$ is jointly $C^1$ on the closed quadrant, so $\xi\mapsto\int_0^\eta F(\xi,r)\,dr$ has derivative $\int_0^\eta F_s(\xi,r)\,dr$, and symmetrically in $\eta$. With the upper-endpoint rule this gives continuous second derivatives of the double integral, so $u$ is $C^2$ inside the wedge.
- [Integral of a derivative on an ordered interval](../../real-functions/integration/integral-of-a-derivative-on-an-ordered-interval.md): for the difference $D$ of any two solutions, $D_{\xi\eta}=0$. Integrating along the sides of an interior rectangle $[a,\xi]\times[b,\eta]$ yields $D(\xi,\eta)=D(\xi,b)+D(a,\eta)-D(a,b)$. Let $a,b\downarrow0$; continuity and zero edge data imply $D=0$. No edge derivative of a candidate solution is required.

## Sources

- Victor Ivrii, [*Partial Differential Equations*](https://www.math.toronto.edu/ivrii/PDE-textbook/PDE-textbook.pdf#page=69), snapshot of 7 June 2021 (PDF © 2026, read 11 December 2026), §2.4, Problems to Section 2.4, Problem 2, p. 59. Finding the forced Goursat formula on the wedge is posed as an exercise in this problem. Proposition 2.4.1, (2.4.1)–(2.4.2), p. 53, gives the coordinate change and transformed operator; Example 2.4.1, p. 54, treats the homogeneous equation. The formula above is verified in characteristic-area variables.
