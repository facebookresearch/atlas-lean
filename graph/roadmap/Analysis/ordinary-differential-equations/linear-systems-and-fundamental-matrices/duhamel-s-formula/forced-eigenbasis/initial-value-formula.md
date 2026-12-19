# Initial-value formula in the eigenbasis of a forced system

Let $A$ be a constant real $n\times n$ matrix with a real eigenbasis $v_1,\ldots,v_n$ of $\mathbb R^n$, where $Av_i=\lambda_i v_i$ with $\lambda_i\in\mathbb R$. Let $E=[v_1\ \cdots\ v_n]$ and let $f$ be continuous on an open time interval containing $0$. For $x'=Ax+f$ with $x(0)=b$, put $g(s)=E^{-1}f(s)$ and $a=E^{-1}b$. The solution on the interval is

$$x(t)=\sum_{i=1}^n v_i e^{\lambda_i t}\left(a_i+\int_0^t e^{-\lambda_i s}g_i(s)\,ds\right).$$

Each initial coordinate $a_i$ and forcing coordinate $g_i$ enter only the scalar equation for the same eigenvector. Without prescribed initial data, allowing the $a_i$ to vary gives the general solution.

## Depends on

- [Fréchet derivative at a point](../../../../calculus-in-normed-spaces/frechet-derivatives/derivative-at-a-point.md)
- [Basis of a vector space](../../../../../LinearAlgebra/bases-and-dimension/bases-and-coordinates/bases/vector-space-basis.md)
- [Eigenvector of a linear map](../../../../../LinearAlgebra/eigenvalues-and-canonical-forms/eigenvalues-and-eigenspaces/eigenvalues-and-eigenvectors/has-eigenvector.md)
- [Matrix Operator](../../matrix-operator.md)
- [Oriented interval integral](../../../../../MeasureTheory/integration/interval-circle-and-periodic-integrals/oriented-interval-integral.md): the lower bound is the time at which the initial state is prescribed.
- [Continuous map between topological spaces](../../../../../Topology/topological-spaces/continuous-map.md): continuity of the forcing suffices for the displayed integrals and the classical scalar equations.

## Proof depends on

- [Forcing coordinates in an eigenbasis of a constant system](forcing-coordinates.md): the coordinate equations have forcing $g_i$ and initial values $a_i$.
- [The weighted derivative of Proposition 2.3](../../../../../Biology/epidemiology/vaccination-and-optimal-control/prep-spillover-sensitivity-analysis/has-deriv-at-exp-mul.md): with weight $-\lambda_i$, the product $e^{-\lambda_i t}\xi_i(t)$ has derivative $e^{-\lambda_i t}g_i(t)$.
- [The relaxation with its decay factored out](../../relaxation-eq-exp-mul.md): with scalar rate $-\lambda_i$ the integrated coordinate has the displayed factored form.
- [Integral of a derivative on an ordered interval](../../../../real-functions/integration/integral-of-a-derivative-on-an-ordered-interval.md): integrate on $[0,t]$ for $t\ge0$; for $t<0$ use $[t,0]$ and reverse the oriented integral.
- [Derivative of an interval integral at the upper endpoint](../../../../real-functions/integration/derivative-of-an-interval-integral-at-the-upper-endpoint.md): continuous $g_i$ makes the coordinate integral differentiable with the required integrand.

## Related topics

- [Duhamel's formula (variation of constants)](../../../duhamel-variation-of-constants.md): gives the solution using an operator exponential without choosing an eigenbasis.

## Sources

- Jiří Lebl, [*Notes on Diffy Qs: Differential Equations for Engineers*](https://www.jirka.org/diffyqs/diffyqs.pdf), sixth edition, version 6.11, §3.9.1, pp. 179–181, equations (3.7)–(3.9), the scalar integrating factors and arbitrary constants on p. 180, and the definite-integral formula just before Example 3.9.2. See also §1.4, formula (1.4), p. 41, and Remark 1.4.1, p. 42, for the scalar initial-value formula and the continuity assumption on an open interval.
