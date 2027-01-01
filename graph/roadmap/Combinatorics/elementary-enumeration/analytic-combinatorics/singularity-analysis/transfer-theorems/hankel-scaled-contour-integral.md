# Invariance of the Hankel integral under positive contour scaling

For $h>0$, orient $\mathcal H_h$ from right to left on the ray $t=x+ih$ ($x\geq 0$), counterclockwise along the left semicircle $|t|=h$ from $ih$ to $-ih$, and from left to right on the ray $t=x-ih$ ($x\geq 0$). For complex $s$ put

$$K_s(t)=e^{-t}\exp\bigl(-s\operatorname{Log}(-t)\bigr),$$

where $\operatorname{Log}$ is the principal logarithm on the plane slit along the nonpositive real axis. In particular its value at $-t$ is real when $t<0$. For every $s\in\mathbb C$, the contour integral exists for every $h>0$, and for all $h,k>0$,

$$\int_{\mathcal H_h}K_s(t)\,dt=\int_{\mathcal H_k}K_s(t)\,dt.$$

## Depends on

- [The principal logarithm on the slit plane](../../../../../Analysis/special-functions/elementary-transcendental-functions/exponentials-logarithms-and-powers/principal-logarithm-holomorphic.md)

## Proof depends on

- [Cauchy's theorem for cycles](../../../../../Analysis/complex-analysis/cauchy-theory/the-general-cauchy-theorem-and-integral-formula/sum-curve-integral-eq-zero.md): join the truncated upper ends and the truncated lower ends separately. The resulting closed path lies in the slit domain of $K_s$. Its winding number is locally constant off the trace and [vanishes near infinity](../../../../../Analysis/complex-analysis/cauchy-theory/winding-numbers-of-closed-piecewise-c1-paths/eventually-winding-number-eq-zero.md). The removed ray is connected and extends to infinity, so the winding number is zero along it.
- [ML estimate for contour integrals](../../../../../Analysis/complex-analysis/cauchy-theory/contour-integrals-and-antiderivatives/norm-contour-integral-le.md), for the vanishing integrals over the two connecting segments.
- [Integrability of $e^{-x}x^n$ on $(0,\infty)$](../../../../../Analysis/special-functions/elementary-transcendental-functions/exponential-integral/integrable-on-exp-neg-mul-pow.md), for the ray tails: $|K_s(x\pm ih)|\leq e^{\pi|\operatorname{Im}s|}e^{-x}(x^2+h^2)^{-\operatorname{Re}s/2}$, which is bounded at infinity by an exponential times a polynomial in $x$.

## Sources

- Philippe Flajolet and Robert Sedgewick, [*Analytic Combinatorics*](https://ac.cs.princeton.edu/home/AC.pdf), 1st ed., Cambridge University Press, 2009, §B.3, Theorem B.1, Eq. (14), and Note B.8, p. 745. Theorem B.1 gives the integral for every complex $s$, Eq. (14) gives the unit contour, and Note B.8 permits any positive rescaling of that contour.
