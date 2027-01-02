# A repeated half-root with an exponential series factor

For the equation

$$4x^2y''-4x^2y'+(1-2x)y=0,$$

the indicial equation at zero is $4r(r-1)+1=0$, with repeated root $r=1/2$. For this exponent the Frobenius coefficients satisfy $a_k=a_{k-1}/k$ for $k\ge1$. Normalizing $a_0=1$ gives $a_k=1/k!$ and the positive-side solution

$$y_1(x)=\sqrt{x}\sum_{k=0}^{\infty}\frac{x^k}{k!}=\sqrt{x}\,e^x.$$

## Depends on

- [Power series of the exponential function](../../../special-functions/elementary-transcendental-functions/exponentials-logarithms-and-powers/real-exponential-power-series.md)
- [Frobenius solutions on the positive side of a singular point](positive-side-frobenius-solution.md)
- [Real square root](../../../special-functions/elementary-transcendental-functions/exponentials-logarithms-and-powers/real-square-root/sqrt.md)

## Proof depends on

- [Derivatives and integrals of power laws](../../../real-functions/integration/elementary-derivatives-and-integrals/has-deriv-at-and-integral-power-law.md): differentiate the terms $x^{k+r}$ for positive $x$.
- [Power series of the exponential function](../../../special-functions/elementary-transcendental-functions/exponentials-logarithms-and-powers/real-exponential-power-series.md): identify the series left after extracting the factor $\sqrt{x}$.
- [Real power series differentiated term by term](../../../calculus-in-normed-spaces/analytic-maps/real-termwise-derivatives/differentiable-at-and-has-sum-real-deriv.md): for the first and second derivatives of the power-series factor on an interval about zero.
- [Derivative of a product of functions with values in a normed algebra](../../../calculus-in-normed-spaces/frechet-derivatives/derivative-of-a-product-in-a-normed-algebra.md): for the product of the real factors $\sqrt{x}$ and the power series.
- [Power series agreeing at $1/2, 1/3, 1/4, \dots$ have equal coefficients](../../convergence/coeff-eq-of-tsum-eq-on-inv-nat-add-two.md): for the comparison of coefficients, after rescaling a small interval $0<x<\delta$ to $0<t<1$.

## Sources

- Jiří Lebl, [*Notes on Diffy Qs: Differential Equations for Engineers*](https://www.jirka.org/diffyqs/diffyqs.pdf), sixth edition, version 6.11, §7.3.1, Example 7.3.2, pp. 343–344, from the indicial equation through the normalized exponential solution; §7.1.3–4, pp. 330–331, for manipulating power series.
