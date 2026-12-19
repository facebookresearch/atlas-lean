# A radial derivative takes a wave profile from dimension $n$ to dimension $n+2$

Let $n\ge1$ be an integer, $c>0$, and $I$ an open time interval. Suppose a real $C^3$ profile $u(r,t)$ for $r>0$ and $t\in I$ solves the radial wave equation in dimension $n$:

$$u_{tt}=c^2\left(u_{rr}+\frac{n-1}{r}u_r\right).$$

Then $v(r,t)=u_r(r,t)/r$ solves the radial wave equation in dimension $n+2$ with the same speed:

$$v_{tt}=c^2\left(v_{rr}+\frac{n+1}{r}v_r\right)\qquad(r>0,\ t\in I).$$

Both equations concern the open region away from the center; no regularity at $r=0$ is asserted.

## Depends on

- [Continuous differentiability on a set](../../../../calculus-in-normed-spaces/smooth-maps/continuous-differentiability-on-a-set.md): three continuous derivatives on the open radius-time region suffice for the new profile to have two.

## Proof depends on

- [Symmetry of mixed partial derivatives (Clairaut's theorem)](../../../../real-functions/multivariable-calculus/partial-and-directional-derivatives/partial-derivatives-and-symmetry-of-mixed-partia/iterated-partial-deriv-commute.md): mixed partials commute, so $v_{tt}=r^{-1}\partial_r u_{tt}$. Differentiating the equation gives $c^{-2}v_{tt}=u_{rrr}/r+(n-1)u_{rr}/r^2-(n-1)u_r/r^3$. On the other hand $v_r=u_{rr}/r-u_r/r^2$ and $v_{rr}=u_{rrr}/r-2u_{rr}/r^2+2u_r/r^3$. Adding $(n+1)v_r/r$ gives exactly the same expression.

## Related topics

- [Spherical mean formulas for wave propagators in odd dimensions](wave-propagators-in-odd-dimensions.md): spherical-mean formulas for the Cauchy propagators in odd dimensions instead differentiate in the time parameter.

## Sources

- Victor Ivrii, [*Partial Differential Equations*](https://www.math.toronto.edu/ivrii/PDE-textbook/PDE-textbook.pdf#page=63), snapshot of 7 June 2021 (PDF © 2026, read 11 December 2026), §2.3, Problems to Section 2.3, Problem 14(a), (2.3.26), p. 53. The dimension change is posed as an exercise in this part. The calculation above gives the radial identity away from zero.
