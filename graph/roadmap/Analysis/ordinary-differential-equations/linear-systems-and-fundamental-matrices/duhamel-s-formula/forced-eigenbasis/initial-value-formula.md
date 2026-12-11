# Initial-value formula in the eigenbasis of a forced system

Let $A$ be a constant real $n\times n$ matrix with basis of eigenvectors $v_i$ and corresponding eigenvalues $\lambda_i$. Let $E=[v_1\ \cdots\ v_n]$ and let $f$ be continuous on an open time interval containing $0$. For $x'=Ax+f$ with $x(0)=b$, put $g(s)=E^{-1}f(s)$ and $a=E^{-1}b$. The solution on the interval is

$$x(t)=\sum_{i=1}^n v_i e^{\lambda_i t}\left(a_i+\int_0^t e^{-\lambda_i s}g_i(s)\,ds\right).$$

Each initial coordinate $a_i$ and forcing coordinate $g_i$ enter only the scalar equation for the same eigenvector. Without prescribed initial data, allowing the $a_i$ to vary gives the general solution.

## Depends on

- [Basis of a vector space](../../../../../LinearAlgebra/bases-and-dimension/bases-and-coordinates/bases/vector-space-basis.md)
- [Eigenvector of a linear map](../../../../../LinearAlgebra/eigenvalues-and-canonical-forms/eigenvalues-and-eigenspaces/eigenvalues-and-eigenvectors/has-eigenvector.md)
- [Matrix Operator](../../matrix-operator.md)
- [Oriented interval integral](../../../../../MeasureTheory/integration/oriented-interval-integral.md): the lower bound is the time at which the initial state is prescribed.
- [Continuous map between topological spaces](../../../../../Topology/topological-spaces/continuous-map.md): continuity of the forcing suffices for the displayed integrals and the classical scalar equations.

## Proof depends on

- [Forcing coordinates in an eigenbasis of a constant system](forcing-coordinates.md): the coordinate equations have forcing $g_i$ and initial values $a_i$.
- [Product rule in integral form](../../add-integral-mul-add-integral.md): apply the product rule to $e^{-\lambda_i t}\xi_i(t)$; the two terms involving $\lambda_i\xi_i$ cancel, leaving $e^{-\lambda_i t}g_i(t)$.
- [The relaxation with its decay factored out](../../relaxation-eq-exp-mul.md): with scalar rate $-\lambda_i$ the integrated coordinate has the displayed factored form.
- [Integral of a derivative on an ordered interval](../../../../real-functions/integration/integral-of-a-derivative-on-an-ordered-interval.md): integrating that derivative from $0$ to $t$ retains the initial coordinate.
- [Derivative of an interval integral at the upper endpoint](../../../../real-functions/integration/derivative-of-an-interval-integral-at-the-upper-endpoint.md): continuous $g_i$ makes the coordinate integral differentiable with the required integrand.

## Related topics

- [Duhamel's formula (variation of constants)](../../../duhamel-variation-of-constants.md): gives the solution using an operator exponential without choosing an eigenbasis.

## Sources

- Jiří Lebl, [*Notes on Diffy Qs: Differential Equations for Engineers*](https://www.jirka.org/diffyqs/diffyqs.pdf), sixth edition, version 6.11, §3.9.1, pp. 179–181, equations (3.7)–(3.9), the scalar integrating factors and arbitrary constants on p. 180, and the definite-integral formula just before Example 3.9.2.
