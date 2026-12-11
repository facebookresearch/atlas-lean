# Unit Dirichlet trace for the characteristic step

In the quadrant $x,t>0$, let $u$ take the value one on $0<x<t$ and zero on $0<t<x$. With zero initial displacement and velocity for $x>0$, this is a weak solution of the homogeneous wave equation with Dirichlet data $u(0,t)=1$ for $t>0$. It is not continuous at the initial corner: the initial displacement and the prescribed boundary value have different limits there.

## Depends on

- [Space-time point](../../scalar-conservation-laws-and-entropy-solutions/spacetime-point.md)
- [Partial derivative along a coordinate axis](../../../../real-functions/multivariable-calculus/partial-derivatives-and-symmetry-of-mixed-partia/partial-deriv.md)
- [Bochner integral](../../../../../MeasureTheory/integration/nonnegative-lebesgue-integral/lebesgue-integral/integral.md)

## Proof depends on

- [Green identity for waves on the space-time quadrant](green-identity-for-waves-on-the-spacetime-quadrant.md): use tests vanishing on the spatial boundary to eliminate the unknown normal derivative; the remaining $-u v_x$ wall term uses the prescribed trace one.
- [Fundamental theorem of calculus for absolutely continuous functions](../../../../../MeasureTheory/real-functions/absolutely-continuous-functions/fundamental-theorem-of-calculus/fundamental-theorem-of-calculus-for-absolutely-continuous-functions.md): in the wedge computation the diagonal boundary term reduces to $v(0,0)$, zero for a Dirichlet test.
- [Chain rule for Jacobian matrices](../../../../real-functions/multivariable-calculus/jacobian-matrix/jacobian-matrix-comp.md): the sum of the two diagonal derivatives is the derivative along the characteristic.

## Sources

- Victor Ivrii, [*Partial Differential Equations*](https://www.math.toronto.edu/ivrii/PDE-textbook/PDE-textbook.pdf#page=359), University of Toronto APM346, snapshot of 7 June 2021 (PDF © 2026, read 11 December 2026), §11.4.3, Example 11.4.4, (11.4.9)–(11.4.10) and (11.4.12)–(11.4.13), pp. 348–349.
