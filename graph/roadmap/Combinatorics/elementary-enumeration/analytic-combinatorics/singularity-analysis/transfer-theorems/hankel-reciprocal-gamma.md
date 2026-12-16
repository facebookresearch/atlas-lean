# Hankel integral for the reciprocal gamma function

Take the oriented path $\mathcal H$ from $+\infty+i$ along the line $\operatorname{Im}t=1$ to $i$, then around the left half of the unit circle to $-i$, then along $\operatorname{Im}t=-1$ towards $+\infty-i$. For every $s\in\mathbb C$,

$$
\frac{1}{\Gamma(s)}=-\frac{1}{2\pi i}\int_{\mathcal H} e^{-t}\exp\bigl(-s\operatorname{Log}(-t)\bigr)\,dt.
$$

The integral is improper along the two horizontal rays. At $t=-1$ use $\operatorname{Log}(-t)=0$ and continue along the path using the principal branch. The reciprocal on the left is extended by $0$ at $s=0,-1,-2,\ldots$. Reversing the path gives the orientation used for coefficient extraction and changes the prefactor to $1/(2\pi i)$.



## Expansion

Truncate two positively scaled Hankel paths at a common real abscissa and join their corresponding ends, applying Cauchy's theorem to the resulting cycle in the slit plane. Estimate the connecting segments before sending the truncation to infinity. Contract the scaled path first in $0<\operatorname{Re}s<1$, where the short arc vanishes and the two ray limits are Euler integrals with their respective phases. Apply Euler's gamma integral and reflection in this strip. Establish holomorphy of the integral on the fixed path by locally uniform polynomial-times-exponential bounds (also for the parameter derivative) and extend by the identity theorem. The reciprocal is analytic off the poles by analyticity and nonvanishing of Gamma; at the poles use its analytic extension, or use the reciprocal recurrence to express it locally as a finite product times a reciprocal at a regular argument.

## Depends on

- [The principal logarithm is holomorphic on the slit plane with derivative 1/z](../../../../../Analysis/special-functions/elementary-transcendental-functions/principal-logarithm-holomorphic.md)
- [The complex gamma function has no zeros away from its poles](../../../../../Analysis/special-functions/gamma-function/gamma-function-no-zeros.md)

## Proof depends on

- [Cauchy's theorem for a curve minus small circles](../../../../../Analysis/complex-analysis/cauchy-theory/residues-and-the-argument-principle/residue-theorem/curve-integral-eq-sum-circle-integral.md)
- [Change of variables in a complex line integral](../../../../../Analysis/complex-analysis/cauchy-theory/complex-integration-and-cauchy-s-theorem/contour-integrals-and-antiderivatives/curve-integral-map-eq-comp-mul-deriv.md)
- [ML estimate for contour integrals](../../../../../Analysis/complex-analysis/cauchy-theory/complex-integration-and-cauchy-s-theorem/contour-integrals-and-antiderivatives/norm-contour-integral-le.md)
- [Analyticity of the Gamma function](../../../../../Analysis/special-functions/gamma-function/digamma-and-trigamma-functions/analytic-at-gamma.md)
- [Recurrence of the gamma function](../../../../../Analysis/special-functions/gamma-function/gamma-function-recurrence.md)
- [Integrability of $e^{-t} t^n$ on $(0, \infty)$](../../../../../Analysis/special-functions/elementary-transcendental-functions/exponential-integral/integrable-on-exp-neg-mul-pow.md)

## Sources

- Philippe Flajolet and Robert Sedgewick, *Analytic Combinatorics*, 1st ed., Cambridge University Press, 2009, [§B.3, Theorem B.1, Eqs. (13)–(14) and Note B.8, p. 745](https://ac.cs.princeton.edu/home/AC.pdf); [§B.3, reciprocal gamma and reflection, Eqs. (15), (17), p. 746](https://ac.cs.princeton.edu/home/AC.pdf); [§VI.2, Eqs. (16)–(18), p. 382 (reversed orientation)](https://ac.cs.princeton.edu/home/AC.pdf).
