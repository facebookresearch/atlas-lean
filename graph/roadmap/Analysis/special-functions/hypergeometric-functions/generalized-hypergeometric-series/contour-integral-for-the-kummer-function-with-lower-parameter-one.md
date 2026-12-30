# Contour integral for the Kummer function with lower parameter one

Let $a,z\in\mathbb C$ and $\rho>1$. The Kummer function $M(a,1,z)={}_1F_1(a;1;z)$ satisfies

$$
M(a,1,z)=\frac1{2\pi i}\oint_{|t|=\rho}e^{zt}\Bigl(1-\frac1t\Bigr)^{-a}\frac{dt}t,
$$

with the circle run through once counterclockwise and the principal power. The integrand is holomorphic in $t\in\mathbb C\setminus[0,1]$, so the circle can be replaced by any closed piecewise $C^1$ path in this set that has winding number $1$ about the points of $[0,1]$.

## Depends on

- [Generalized hypergeometric function](generalized-hypergeometric-value.md)
- [Generalized hypergeometric coefficient](generalized-hypergeometric-coefficient.md)
- [Principal value of a complex power](../../elementary-transcendental-functions/exponentials-logarithms-and-powers/the-principal-logarithm-of-a-product/principal-value-of-a-complex-power.md)

## Proof depends on

- [Binomial series for $(1-z)^{-a}$](../../../sequences-and-series/power-series/binomial-series-for-one-minus-z-to-minus-a.md)
- [Cauchy's theorem for cycles](../../../complex-analysis/cauchy-theory/the-general-cauchy-theorem-and-integral-formula/sum-curve-integral-eq-zero.md), for the change of the path
- [Vanishing of closed-path integrals in the presence of a primitive](../../../complex-analysis/cauchy-theory/contour-integrals-and-antiderivatives/closed-path-integrals-of-a-function-with-a-primitive.md), for the integrals of $t^m$ with $m\ne-1$ over the circle

## Expansion

First compare the statement with the contour integrals in the cited section. The proof expands the power in $1/t$ and the exponential in $t$ and integrates term by term; only the terms with $t^{-1}$ contribute.

## Sources

- F. W. J. Olver et al. (eds.), *NIST Digital Library of Mathematical Functions*, §13.4(ii), <https://dlmf.nist.gov/13.4.ii>, for contour integrals of Kummer functions, as background (not read; unverified).

The statement in this form and its proof are derived here.
