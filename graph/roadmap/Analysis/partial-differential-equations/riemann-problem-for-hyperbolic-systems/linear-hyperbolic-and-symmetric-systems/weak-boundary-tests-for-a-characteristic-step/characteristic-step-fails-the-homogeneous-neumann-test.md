# Characteristic step fails the homogeneous Neumann test

In $x,t>0$ take $u=1$ for $0<x<t$ and $u=0$ for $0<t<x$. This step is not a weak solution to $u_{tt}-u_{xx}=0$ on the half-line with zero initial displacement, zero initial velocity and $u_x(0,t)=0$. In the weak test from integration by parts one would need

$$\int_{0<x<t}(v_{tt}-v_{xx})\,dx\,dt-\int_0^\infty v_x(0,t)\,dt=0$$

for all smooth tests compactly supported on the closed quadrant. A test nonzero at the corner violates the identity. The value assigned to $u$ on the characteristic itself does not enter either integral.

## Depends on

- [Space-time point](../../scalar-conservation-laws-and-entropy-solutions/spacetime-point.md): the linked encoding puts time first; here the ordered coordinates of the plane are written $(x,t)$, with space first.
- [Partial derivative along a coordinate axis](../../../../real-functions/multivariable-calculus/partial-and-directional-derivatives/partial-derivatives-and-symmetry-of-mixed-partia/partial-deriv.md)
- [Bochner integral](../../../../../MeasureTheory/integration/nonnegative-lebesgue-integral/lebesgue-integral/integral.md)

## Proof depends on

- [Green identity for waves on the space-time quadrant](green-identity-for-waves-on-the-spacetime-quadrant.md): for zero Neumann and initial data only the volume test and the $-u v_x$ wall term remain; the trace of this example is one on the open wall.
- [Fubini's theorem for iterated integrals](../../../../../MeasureTheory/integration/product-measures-and-iterated-integrals/iterated-integrals/integral-integral-swap.md): integrate the time derivative over $t>x$ and the spatial derivative over $0<x<t$.
- [Chain rule for Jacobian matrices](../../../../real-functions/multivariable-calculus/jacobian-matrix/jacobian-matrix-comp.md): on the diagonal the derivative of $v(s,s)$ is $v_x(s,s)+v_t(s,s)$.
- [Fundamental theorem of calculus for absolutely continuous functions](../../../../../MeasureTheory/real-functions/absolutely-continuous-functions/fundamental-theorem-of-calculus/fundamental-theorem-of-calculus-for-absolutely-continuous-functions.md): compact support removes the endpoint at infinity. The residual is nonzero when the test is nonzero at the corner.
- [Extension lemma for smooth functions](../../../../../Geometry/differential-geometry/differentiable-manifolds/smooth-bump-functions-and-partitions-of-unity/exists-cont-mdiff-eq-on-tsupport-subset.md): take a smooth function equal to one on a small closed ball about the origin, with support in a larger bounded ball in the plane, and restrict it to the quadrant. This gives an admissible Neumann test nonzero at the corner.
- [The graph of a measurable function is a null set](../../../../../MeasureTheory/lebesgue-measure/null-sets/graphs-of-measurable-functions/measurable-set-and-volume-eq-zero-graph.md): apply this to the identity function on the line. Changing a bulk value on the diagonal leaves the integral unchanged; the open spatial wall does not meet that diagonal.

## Sources

- Victor Ivrii, [*Partial Differential Equations*](https://www.math.toronto.edu/ivrii/PDE-textbook/PDE-textbook.pdf#page=358), University of Toronto APM346, snapshot of 7 June 2021 (PDF © 2026, read 11 December 2026), §11.4.3, Example 11.4.4, wedge test following (11.4.11) on p. 348; §11.4.1, role of the test space in a weak boundary problem, pp. 345–346.
