# Fourier transforms of point masses and plane waves

For $a\in\mathbb R$, let $\delta_a$ act on a Schwartz test by evaluation at $a$. Use cycle frequency on the line: $\mathcal F_c\varphi(\xi)=\int_{\mathbb R}e^{-2\pi i x\xi}\varphi(x)\,dx$, extended to distributions by bilinear transposition. Then, as tempered distributions,

$$
(\mathcal F_c\delta_a)(\xi)=e^{-2\pi i a\xi},\qquad
\mathcal F_c\bigl(x\mapsto e^{2\pi i ax}\bigr)=\delta_a.
$$

With the symmetric angular normalization on $\mathbb R^n$ instead, the Fourier transform of the point mass at the origin is the constant distribution $(2\pi)^{-n/2}$. Each regular distribution here uses ordinary Lebesgue measure.

## Depends on

- [Delta distribution](../tempered-distributions/definitions-and-examples/delta-distribution.md)
- [Regular tempered distributions of polynomially weighted integrable functions](../tempered-distributions/definitions-and-examples/regular-tempered-distribution.md)
- [Angular Fourier transforms on tempered distributions](angular-fourier-transforms-on-tempered-distributions.md)
- [Real $n$-space with the Euclidean norm](../../function-spaces/radial-sobolev-embedding/rn.md)
- [Euclidean Volume](../../../Geometry/convex-geometry/convex-bodies/symmetric-mahler-volume-bound/euclidean-volume.md)
- [Bochner integral](../../../MeasureTheory/integration/nonnegative-lebesgue-integral/lebesgue-integral/integral.md)
- [Fourier integral at an inverse continuous character](../../harmonic-analysis/continuous-character-fourier-integrals/fourier-integral.md)

## Proof depends on

- [Fourier transform on the Schwartz space](../../harmonic-analysis/fourier-transform/fourier-transform-clm.md): evaluate the transformed test at the support of the point mass.
- [Fourier inversion formula](../../harmonic-analysis/fourier-transform/fourier-inv-fourier-eq.md): Fourier inversion at $a$ evaluates the pairing of the positive-phase plane wave with the transform of a test.

## Sources

- Peter Woit, [*Notes on Distributions*](https://www.math.columbia.edu/~woit/fourier-analysis/distributions.pdf#page=12), dated April 26, 2020, §5, both displayed shifted point-mass and plane-wave transforms on pp. 12–13.
- John K. Hunter and Bruno Nachtergaele, [*Applied Analysis*, Chapter 11](https://www.math.ucdavis.edu/~hunter/book/ch11.pdf#page=21), §11.6, Example 11.31, p. 307 (point mass at the origin in the symmetric angular convention).
