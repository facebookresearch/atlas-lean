# A repeated half-root with an exponential series factor

For the equation

$$4x^2y''-4x^2y'+(1-2x)y=0,$$

the indicial equation at zero is $4r(r-1)+1=0$, with repeated root $r=1/2$. For this exponent the Frobenius coefficients satisfy $a_k=a_{k-1}/k$ for $k\ge1$. Normalizing $a_0=1$ gives $a_k=1/k!$ and the positive-side solution

$$y_1(x)=\sqrt{x}\sum_{k=0}^{\infty}\frac{x^k}{k!}=\sqrt{x}\,e^x.$$

## Depends on

- [Frobenius solutions on the positive side of a singular point](positive-side-frobenius-solution.md)
- [Real square root](../../../special-functions/elementary-transcendental-functions/real-square-root/sqrt.md)

## Proof depends on

- [Derivatives and integrals of power laws](../../../real-functions/integration/elementary-derivatives-and-integrals/has-deriv-at-and-integral-power-law.md): differentiate the terms $x^{k+r}$ for positive $x$.
- [Power series of the exponential function](../../../special-functions/elementary-transcendental-functions/real-exponential-power-series.md): identify the series left after extracting the factor $\sqrt{x}$.
- [Termwise differentiation of locally normally convergent holomorphic series](../../convergence/normal-convergence-of-series-of-functions/has-deriv-at-tsum.md): this applies to the ordinary power-series factor on smaller complex discs under local normal convergence; the fractional power is differentiated separately on $x>0$.

## Expansion

Attach the local normal convergence needed to differentiate the power-series factor twice and the coefficient comparison after removing the leading power in Lebl’s Example 7.3.2, pp. 343–344 (§7.1.3–4, pp. 330–331).

## Sources

- Jiří Lebl, [*Notes on Diffy Qs: Differential Equations for Engineers*](https://www.jirka.org/diffyqs/diffyqs.pdf), sixth edition, version 6.11, §7.3.1, Example 7.3.2, pp. 343–344, from the indicial equation through the normalized exponential solution; §7.1.3–4, pp. 330–331, for manipulating power series.
