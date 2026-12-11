# Characteristic step fails the homogeneous Neumann test

In $x,t>0$ take $u=1$ for $0<x<t$ and $u=0$ for $0<t<x$. This step is not a weak solution to $u_{tt}-u_{xx}=0$ on the half-line with zero initial displacement, zero initial velocity and $u_x(0,t)=0$. In the weak test from integration by parts one would need

$$\int_{0<x<t}(v_{tt}-v_{xx})\,dx\,dt-\int_0^\infty v_x(0,t)\,dt=0$$

for all smooth tests compactly supported on the closed quadrant. A test nonzero at the corner violates the identity. The value assigned to $u$ on the characteristic itself does not enter either integral.

## Depends on

- [Space-time point](../../scalar-conservation-laws-and-entropy-solutions/spacetime-point.md)
- [Partial derivative along a coordinate axis](../../../../real-functions/multivariable-calculus/partial-derivatives-and-symmetry-of-mixed-partia/partial-deriv.md)
- [Bochner integral](../../../../../MeasureTheory/integration/nonnegative-lebesgue-integral/lebesgue-integral/integral.md)

## Proof depends on

- [Green identity for waves on the space-time quadrant](green-identity-for-waves-on-the-spacetime-quadrant.md): for zero Neumann and initial data only the volume test and the $-u v_x$ wall term remain; the trace of this example is one on the open wall.
- [Fundamental theorem of calculus for absolutely continuous functions](../../../../../MeasureTheory/real-functions/absolutely-continuous-functions/fundamental-theorem-of-calculus/fundamental-theorem-of-calculus-for-absolutely-continuous-functions.md): after integration over the wedge, evaluating this diagonal derivative leaves the corner value.
- [Fubini's theorem for iterated integrals](../../../../../MeasureTheory/integration/iterated-integrals/integral-integral-swap.md): integrate the time derivative over $t>x$ and the spatial derivative over $0<x<t$.
- [Chain rule for Jacobian matrices](../../../../real-functions/multivariable-calculus/jacobian-matrix/jacobian-matrix-comp.md): on the diagonal the derivative of $v(s,s)$ is $v_x(s,s)+v_t(s,s)$.

## Sources

- Victor Ivrii, [*Partial Differential Equations*](https://www.math.toronto.edu/ivrii/PDE-textbook/PDE-textbook.pdf#page=358), University of Toronto APM346, snapshot of 7 June 2021 (PDF © 2026, read 11 December 2026), §11.4.3, Example 11.4.4, wedge test following (11.4.11) on p. 348; §11.4.1, role of the test space in a weak boundary problem, pp. 345–346.
