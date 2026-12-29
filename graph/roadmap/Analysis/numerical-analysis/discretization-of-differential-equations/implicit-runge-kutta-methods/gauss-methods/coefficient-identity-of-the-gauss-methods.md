# Coefficient identity and positive weights of the Gauss methods

Let $(A,b,c)$ be the tableau of the $s$-stage [Gauss method](gauss-method.md). Then

$$
b_i>0\qquad\text{and}\qquad b_ia_{ij}+b_ja_{ji}=b_ib_j\qquad(1\le i,j\le s).
$$

## Depends on

- [Gauss method](gauss-method.md)

## Proof depends on

- [The conditions B(s) and C(s) determine a method with distinct nodes](collocation-methods-and-the-simplifying-conditions.md): the coefficients are integrals of the Lagrange basis polynomials.
- [Integral of a derivative on an ordered interval](../../../../real-functions/integration/integral-of-a-derivative-on-an-ordered-interval.md): for the integral over $[0,1]$ of the derivative of a product of two primitives.
- [Derivative of an interval integral at the upper endpoint](../../../../real-functions/integration/derivative-of-an-interval-integral-at-the-upper-endpoint.md): for the derivatives of these primitives.
- [Gaussian quadrature is exact to degree 2n + 1](../../../quadrature-interpolation-and-differentiation/numerical-quadrature/gaussian-quadrature-is-exact-to-degree-2n-plus-1.md): applied to the derivative of the product of the primitives of two Lagrange basis polynomials, which has degree at most $2s-1$.
- [The weights of Gaussian quadrature are positive](../../../quadrature-interpolation-and-differentiation/numerical-quadrature/gaussian-quadrature-weights-are-positive.md)

## Related topics

- [Runge–Kutta methods preserving quadratic invariants](../../geometric-numerical-integration/runge-kutta-methods-preserving-quadratic-invariants.md): a consequence of the identity.
- [Symplectic Runge–Kutta methods](../../geometric-numerical-integration/symplectic-runge-kutta-methods.md): a consequence of the identity for Hamiltonian systems.

## Sources

- D. Cohen, *Geometric numerical integration*, course summaries, summer semester 2012, summary of Chapter 5, where the Gauss collocation methods are given as examples of Runge–Kutta methods with this identity. <https://www.math.chalmers.se/~cohend/Teach/GeoSS12/z5.pdf> The summary does not state $b_i>0$, which is the [positivity of the weights of Gaussian quadrature](../../../quadrature-interpolation-and-differentiation/numerical-quadrature/gaussian-quadrature-weights-are-positive.md), as the $b_i$ are these weights.
