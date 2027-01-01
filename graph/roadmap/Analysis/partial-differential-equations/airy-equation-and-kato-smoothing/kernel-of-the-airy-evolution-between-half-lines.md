# The Airy evolution from the right half-line to the left half-line has kernel $\ell^{-1}\mathrm{Ai}((y-x)/\ell)$, $\ell=(3t)^{1/3}$

For $t>0$ let $U(t)$ be the unitary operator on $L^2(\mathbb R)$ given in Fourier space by multiplication by $e^{-it\xi^3}$ (the evolution of $u_t=u_{xxx}$; for Schwartz data it is the Fourier solution of the Airy equation at time $-t$). Put $\ell=(3t)^{1/3}$. The function $(x,y)\mapsto\ell^{-1}\mathrm{Ai}((y-x)/\ell)$ is square integrable on $(-\infty,0)\times(0,\infty)$, and for every $f\in L^2(\mathbb R)$ vanishing almost everywhere on $(-\infty,0)$,

$$(U(t)f)(x)=\frac1\ell\int_0^\infty\mathrm{Ai}\Bigl(\frac{y-x}\ell\Bigr)f(y)\,dy\qquad\text{for almost every }x<0 .$$

For $f$ smooth with compact support in $(0,\infty)$, with $U(t)f$ given by its Fourier integral, the identity holds for every $x<0$.

## Depends on

- [Fourier solution of the Airy equation](airy-solution.md)
- [Plancherel inner-product identity on $L^2$](../../harmonic-analysis/time-frequency-representations/plancherel-inner-product-identity.md): unitarity of $U(t)$.

## Proof depends on

- [For every $a>0$, $\mathrm{Ai}(s)=\frac1{2\pi}\int_{\mathbb R}e^{i((v+ia)^3/3+s(v+ia))}\,dv$, an absolutely convergent integral independent of $a$](../../special-functions/airy-equation-at-zero/airy-function-as-a-shifted-contour-integral.md): the absolutely convergent shifted integral for $\mathrm{Ai}$.
- [Cauchy–Goursat theorem for rectangles](../../complex-analysis/cauchy-theory/contour-integrals-over-rectangles/boundary-integral-eq-zero.md): shifting the frequency integral off the real line.
- [Fubini's theorem for iterated integrals](../../../MeasureTheory/integration/product-measures-and-iterated-integrals/iterated-integrals/integral-integral-swap.md): exchanging the shifted frequency integral with the integral in $y$.
- [Real-axis estimates for the Airy functions](../../asymptotic-analysis/oscillator-averaging-and-turning-points/airy-real-axis-estimates.md): decay of $\mathrm{Ai}$ on the positive axis.
- [Operators determined by square-integrable kernels](../../operator-theory/integral-and-multiplication/square-integrable-kernels/operators-and-kernel-norms.md): the kernel operator is bounded.
- [Smooth compactly supported functions are dense in $L^p$](../../../MeasureTheory/lp-spaces/density-of-smooth-functions-in-l/dense-has-compact-support-cont-diff.md): extension from smooth data.
- [A cutoff that rises from zero to one](../../calculus-in-normed-spaces/smooth-maps/smooth-transition-functions/a-cutoff-that-rises-from-zero-to-one.md): the smooth transition construction.

## Related topics

- [Airy Kernel](../../../Probability/stochastic-processes/stochastic-heat-equation-and-kpz/airy-kernel.md): the same kernel expression as a definition of the Airy semigroup kernel.

## Expansion

- Formalize the kernel of the Airy evolution between half-lines.

## Sources

- The result is derived here.
