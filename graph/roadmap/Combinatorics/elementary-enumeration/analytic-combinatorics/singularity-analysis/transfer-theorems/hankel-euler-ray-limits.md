# Shrinking Hankel contours and the two Euler ray limits

Fix a real $s<0$. For $h>0$ and $t$ off the nonnegative real axis, let $\mathcal H_h$ and $K_s(t)$ be the [oriented Hankel contour and integrand](hankel-scaled-contour-integral.md). Let $U_h$ and $L_h$ be the integrals of $K_s(t)\,dt$ over the upper and lower rays, with their specified orientations, and let $A_h$ be its integral along the left semicircle. Then, as $h\downarrow 0$,

$$
U_h\longrightarrow -e^{i\pi s}\Gamma(1-s),\qquad
L_h\longrightarrow e^{-i\pi s}\Gamma(1-s),\qquad
A_h\longrightarrow 0.
$$

Here $\Gamma(1-s)=\int_0^\infty e^{-x}x^{-s}\,dx$. On approaching the positive real axis in the $t$-plane from above, the argument of $-t$ tends to $-\pi$; approaching from below, it tends to $\pi$. The upper ray's orientation contributes the separate minus sign.

## Depends on

- [The scaled Hankel contour and its integrand](hankel-scaled-contour-integral.md).
- [The complex Gamma function and its Euler integral](../../../../../Analysis/special-functions/gamma-function/gamma-function-no-zeros.md), for its normalization at $1-s>0$.

## Proof depends on

- [ML estimate for contour integrals](../../../../../Analysis/complex-analysis/cauchy-theory/contour-integrals-and-antiderivatives/norm-contour-integral-le.md), on the shrinking semicircle of length $\pi h$.
- [Integrability of $e^{-x}x^n$ on $(0,\infty)$](../../../../../Analysis/special-functions/elementary-transcendental-functions/exponential-integral/integrable-on-exp-neg-mul-pow.md). For $0<h\leq 1$, the ray integrands have norm at most $e^{-x}(1+x)^{-s}$, bounded by an integrable exponential times a polynomial.
- [The dominated convergence theorem](../../../../../MeasureTheory/integration/convergence-theorems-and-modes-of-convergence/dominated-convergence-theorem/dominated-convergence-theorem-along-a-countably-generated-filter.md), to pass to the boundary value on each ray under that bound.

## Sources

- Philippe Flajolet and Robert Sedgewick, [*Analytic Combinatorics*](https://ac.cs.princeton.edu/home/AC.pdf), 1st ed., Cambridge University Press, 2009, §B.3, Note B.8, p. 745, the two limits used in the proof of Eq. (13); Eq. (14) gives the three contour pieces. The domination estimate follows from the rays in (14).
