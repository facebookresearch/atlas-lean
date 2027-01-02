# The Kummer function on the positive imaginary axis as a sum of two loop integrals

Let $a\in\mathbb C$, $R>0$ and $0<\varepsilon<1$. Let $\mathcal C_\varepsilon$ be the path around the half-line $[0,\infty)$ and $(-v)^{-s}$ the power on it as in [Hankel's loop integral](../../gamma-function/hankel-loop-integral-for-the-reciprocal-gamma-function.md): the path comes from $+\infty$ on the upper side of the half-line, runs counterclockwise around the circle $|v|=\varepsilon$ and returns to $+\infty$ on the lower side, and $\arg(-v)$ increases from $-\pi$ to $\pi$. Then

$$
M(a,1,iR)=\frac{e^{i\pi a/2}}{2\pi}\Bigl(e^{iR}\int_{\mathcal C_\varepsilon}e^{-Rv}(-v)^{-a}(1+iv)^{a-1}\,dv+i\int_{\mathcal C_\varepsilon}e^{-Rv}(-v)^{a-1}(1-iv)^{-a}\,dv\Bigr),
$$

where $M(a,1,z)={}_1F_1(a;1;z)$ is the Kummer function and the powers of $1+iv$ and $1-iv$, which have positive real part on the path, are principal. On the two sides of the half-line the integrands are boundary values, as in Hankel's integral.

The first integral comes from the point $t=1$ and the second from the point $t=0$ of the [contour integral for $M(a,1,z)$](contour-integral-for-the-kummer-function-with-lower-parameter-one.md).

## Depends on

- [Generalized hypergeometric function](generalized-hypergeometric-value.md)
- [Hankel's loop integral for the reciprocal gamma function](../../gamma-function/hankel-loop-integral-for-the-reciprocal-gamma-function.md), for the path and the power

## Proof depends on

- [Contour integral for the Kummer function with lower parameter one](contour-integral-for-the-kummer-function-with-lower-parameter-one.md)
- [Cauchy's theorem for cycles](../../../complex-analysis/cauchy-theory/the-general-cauchy-theorem-and-integral-formula/sum-curve-integral-eq-zero.md), for the change of the contour, on paths of finite height at a positive distance from the two half-lines
- [Vanishing of closed-path integrals in the presence of a primitive](../../../complex-analysis/cauchy-theory/contour-integrals-and-antiderivatives/closed-path-integrals-of-a-function-with-a-primitive.md), for the winding numbers of these paths
- [Identity theorem for analytic functions](../../../complex-analysis/cauchy-theory/identity-theorem-for-analytic-functions.md), for the two forms of the integrand

## Expansion

First compare the statement with the connection formula in the cited section, whose two terms are Kummer functions of the second kind. The proof cuts the loop at a finite height, splits it into a path around the vertical half-line above $0$ and one around the half-line above $1$, moves each of them to its half-line and then lets the height tend to infinity, where $e^{iRt}$ tends to $0$.

## Sources

- F. W. J. Olver et al. (eds.), *NIST Digital Library of Mathematical Functions*, §13.2(vii), <https://dlmf.nist.gov/13.2.vii>, for the connection formulas of Kummer functions, as background (not read; unverified).

The statement in this form and its proof are derived here.
