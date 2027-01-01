# Logarithmic companion of the square-root exponential solution

For $4x^2y''-4x^2y'+(1-2x)y=0$, put $y_1(x)=\sqrt{x}\,e^x$. A second independent solution near zero on the positive side has the form

$$y_2(x)=y_1(x)\log x+\sqrt{x}\sum_{k=0}^{\infty} b_k x^k.$$

After a real number $b_0$ is fixed, substitution into the equation determines the coefficients; the first three relations are

$$b_1=b_0-1,\qquad b_2=\frac{2b_1-1}{4},\qquad b_3=\frac{6b_2-1}{18}.$$

The general real solution on an interval $0<x<\varepsilon$ where both solutions are defined is $A y_1+B y_2$ for real constants $A,B$.

## Depends on

- [Real square root](../../../special-functions/elementary-transcendental-functions/exponentials-logarithms-and-powers/real-square-root/sqrt.md)
- [Power series of the exponential function](../../../special-functions/elementary-transcendental-functions/exponentials-logarithms-and-powers/real-exponential-power-series.md)
- [Frobenius solutions on the positive side of a singular point](positive-side-frobenius-solution.md)
- [Real logarithm](../../../special-functions/elementary-transcendental-functions/exponentials-logarithms-and-powers/real-logarithm/log.md)
- [Linearly independent family](../../../../LinearAlgebra/bases-and-dimension/bases-and-coordinates/bases/linear-independent.md)

## Proof depends on

- [A repeated half-root with an exponential series factor](repeated-half-root-exponential-solution.md): the logarithmic term multiplies the normalized first solution, not the new power series.
- [The principal logarithm is holomorphic on the slit plane with derivative 1/z](../../../special-functions/elementary-transcendental-functions/exponentials-logarithms-and-powers/principal-logarithm-holomorphic.md): restricted to $x>0$ this gives the derivative $1/x$ of the real logarithm in the logarithmic term.
- [Derivatives and integrals of power laws](../../../real-functions/integration/elementary-derivatives-and-integrals/has-deriv-at-and-integral-power-law.md), for the derivatives of $x^{\pm1/2}$ on $x>0$
- [Derivative of the real exponential](../../../ordinary-differential-equations/boundary-value-problems-and-sturm-theory/sturm-liouville-dirichlet-problem/green-functions-for-dirichlet-problems/real-exponential-derivative.md)
- [Derivative of a product of functions with values in a normed algebra](../../../calculus-in-normed-spaces/frechet-derivatives/derivative-of-a-product-in-a-normed-algebra.md)
- [Termwise higher derivatives on a real interval](../../../calculus-in-normed-spaces/analytic-maps/real-termwise-derivatives/has-sum-iterated-real-deriv-of-power-ser.md), for $\sum_k b_k x^k$
- [Power series agreeing at $1/2, 1/3, 1/4, \dots$ have equal coefficients](../../convergence/coeff-eq-of-tsum-eq-on-inv-nat-add-two.md)
- [Constancy from a zero right derivative](../../../real-functions/differential-calculus/mean-value-and-taylor-theorems/constancy-from-a-zero-right-derivative.md)

## Sources

- Jiří Lebl, [*Notes on Diffy Qs: Differential Equations for Engineers*](https://www.jirka.org/diffyqs/diffyqs.pdf), 6th ed., v6.11, §7.3.1, Example 7.3.2, p. 344: the logarithmic ansatz, the first three coefficient relations and the general solution are stated. The coefficient calculation is posed as an exercise in the text of the example, not a separately numbered exercise. See also §7.3.2(iv), p. 346, for the repeated-root pattern.
