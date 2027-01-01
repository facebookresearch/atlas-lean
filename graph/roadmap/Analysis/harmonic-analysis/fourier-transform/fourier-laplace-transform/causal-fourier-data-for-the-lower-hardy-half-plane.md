# Causal Fourier data for square-integrable slices in the lower half-plane

For a holomorphic function $F$ on $\operatorname{Im} z<0$, write $F_\eta(\xi)=F(\xi-i\eta)$ for $\eta>0$. Then $\sup_{\eta>0}\|F_\eta\|_{L^2(\mathbb R)}<\infty$ if and only if there is a unique $u\in L^2(\mathbb R)$ vanishing almost everywhere on $(-\infty,0)$ such that

$$
F(z)=\frac1{\sqrt{2\pi}}\int_0^\infty u(x)e^{-ixz}\,dx\qquad(\operatorname{Im}z<0).
$$

With this unitary angular-frequency convention, $\sup_{\eta>0}\|F_\eta\|_2=\|u\|_2$, and $F_\eta$ converges in $L^2$ to the Fourier transform of $u$ as $\eta\downarrow0$. No pointwise boundary trace or absolutely convergent integral on the real axis is assumed.

## Depends on

- [Fourier–Laplace transform](fourier-laplace.md): use negative phase and the angular variable rather than the cyclic variable; the factor $1/\sqrt{2\pi}$ makes the real-axis transform unitary.
- [Holomorphic function](../../../complex-analysis/cauchy-theory/cauchy-riemann-equations/holomorphic-function.md): the analytic domain is the open lower half-plane.
- [The space $L^p$ of a measure](../../../../MeasureTheory/lp-spaces/normed-and-ordered-structure-of-lp-spaces/lp-space-of-a-measure/lp.md): $L^2(\mathbb R)$ is the case $p=2$, Lebesgue measure on $\mathbb R$ and complex values.
- [$L^2$ Fourier transforms as limits of integrals over balls](../../time-frequency-representations/l2-fourier-transforms-as-limits-of-integrals-over-balls.md): take $n=1$; the Fourier transform of $u$ is $\mathcal F_2u$, with phase $e^{-ix\xi}$ and prefactor $(2\pi)^{-1/2}$.
- [Bochner integral](../../../../MeasureTheory/integration/nonnegative-lebesgue-integral/lebesgue-integral/integral.md): the integral in the display, for Lebesgue measure on $(0,\infty)$.

## Proof depends on

- [Horizontal slices of the half-line transform of a square-integrable function](horizontal-slices-of-the-half-line-transform-of-a-square-integrable-function.md): the forward direction, the norm identity and the limit of the slices.
- [Moving the inverse $L^2$ Fourier transform across a bilinear integral](../../time-frequency-representations/moving-the-inverse-l2-fourier-transform-across-a-bilinear-integral.md): the bilinear duality for $\mathcal F_2^{-1}$.
- [Decay on horizontal strips of the Fourier–Laplace transform of a test function](strip-decay-of-the-fourier-laplace-transform-of-a-test-function.md): the entire functions $H$ and their $C/(1+\xi^2)$ bound on strips.
- [Cauchy–Goursat theorem for rectangles](../../../complex-analysis/cauchy-theory/contour-integrals-over-rectangles/boundary-integral-eq-zero.md): vanishing of the boundary integral of a holomorphic function over a rectangle.
- [Vanishing after every compactly supported smooth test](../../../distributions/smooth-tests-detect-almost-everywhere-vanishing/vanishing-after-every-compactly-supported-smooth.md): a locally integrable function orthogonal to every test function vanishes almost everywhere.
- [Plancherel inner-product identity on $L^2$](../../time-frequency-representations/plancherel-inner-product-identity.md): the Fourier transform preserves inner products on $L^2$.
- [The L² Fourier transform agrees with the Fourier integral on L¹ ∩ L²](../the-l2-fourier-transform-agrees-with-the-fourier-integral-on-l1-cap-l2.md): the transforms of $e^{\eta x}\phi$ as integrals.
- [Monotone convergence theorem with suprema](../../../../MeasureTheory/integration/monotone-convergence-theorem/lintegral-i-sup.md): the limits $\eta\to\infty$ and $\eta\downarrow0$ of $\int e^{-2\eta x}|u|^2$.
- [Tonelli's theorem for iterated integrals](../../../../MeasureTheory/integration/product-measures-and-iterated-integrals/iterated-integrals/lintegral-lintegral-swap.md): exchanging the order of the nonnegative integrals over the vertical sides.
- [Hölder's inequality for functions with values in $[0, \infty]$](../../../../MeasureTheory/lp-spaces/h-lder-and-minkowski-inequalities-for-integrals/h-lder-s-inequality/lintegral-mul-le-lp-mul-lq.md): the Cauchy–Schwarz bounds.
- [$L^q \subseteq L^p$ for a finite measure and $p \le q$](../../../../MeasureTheory/lp-spaces/inclusions-between-lp-spaces/finite-measure-spaces/mono-exponent.md): locally square-integrable functions are locally integrable.
- [Continuous functions equal almost everywhere agree everywhere](../../../../MeasureTheory/measures/regular-measures/supports-and-positivity-of-measures/equality-of-continuous-functions-almost-everywhere.md): continuous functions that agree almost everywhere for Lebesgue measure agree everywhere.

## Related topics

- [Paley–Wiener theorem for positive-frequency functions on the line](../../../distributions/sato-hyperfunctions-and-frequency-splitting/paley-wiener-half-plane-frequency-splitting.md): the same correspondence on the upper half-plane, stated on the Fourier side.

## Expansion

- Expand the planned $L^2$ prerequisites: the agreement of the $L^2$ transform with the Fourier integral on $L^1\cap L^2$ and the limits over balls.

## Sources

- Victor Ivrii, [*Partial Differential Equations*](https://www.math.toronto.edu/ivrii/PDE-textbook/PDE-textbook.pdf#page=202), University of Toronto APM346, snapshot of 7 June 2021 (PDF © 2026, read 11 December 2026): the transform with negative phase is (5.2.B.1) in Appendix 5.2.B, printed p. 191 (there with the factor $1/(2\pi)$), and the unitary normalization $1/\sqrt{2\pi}$ is the choice in §5.2.1, Theorem 5.2.2(iii), pp. 184–185.
- Gerald Teschl, [*Mathematical Methods in Quantum Mechanics*, second edition](https://www.mat.univie.ac.at/~gerald/ftp/book-schroe/schroe2.pdf#page=202), AMS Graduate Studies in Mathematics 157 (2014), §7.1, Theorem 7.5, printed p. 190, for the unitary Fourier transform on square-integrable inputs.



- J. R. Partington, *Nearly Invariant Subspaces and their Applications* (2026), §1.1, p. 4, (1.3) and its norm identity. The half-line Laplace transform maps onto the right-half-plane Hardy space; substituting $s=iz$ and multiplying by $(2π)^{-1/2}$ gives the lower-half-plane convention, the norm identity and uniqueness here. Ivrii’s Theorem 5.2.B.1, printed p. 192 of the cited snapshot, also gives the equivalence.

The convergence in $L^2$ of the horizontal slices to the Fourier transform of the input is derived here.
