# The Fourier transform of a polynomial distribution on the line

On $\mathbb R$ use the forward Fourier transform with phase $e^{-2\pi i x\xi}$ and ordinary Lebesgue measure. Extend this transform to distributions by $\langle\mathcal F_cT,\varphi\rangle=\langle T,\mathcal F_c\varphi\rangle$. Let a polynomial $p$ with complex coefficients act on Schwartz tests by $\langle T_p,\varphi\rangle=\int_{\mathbb R}p(x)\varphi(x)\,dx$. The Fourier transform of $T_p$ is a finite linear combination of distributional derivatives of the point mass at zero, including the point mass itself. Here the $j$th derivative acts by $\langle\delta_0^{(j)},\varphi\rangle=(-1)^j\varphi^{(j)}(0)$.

## Depends on

- [Regular tempered distributions of polynomially weighted integrable functions](../tempered-distributions/definitions-and-examples/regular-tempered-distribution.md)
- [Delta distribution](../tempered-distributions/definitions-and-examples/delta-distribution.md)
- [Angular Fourier transforms on tempered distributions](angular-fourier-transforms-on-tempered-distributions.md)
- [Polynomials in one variable over a semiring](../../../Algebra/polynomials/univariate-polynomial-arithmetic/polynomial-ring.md)
- [Continuous dual of a topological module](../../../Topology/topological-modules/dual-space.md)
- [Mixed Partial](../spaces-of-test-functions/mixed-partial.md)
- [Bochner integral](../../../MeasureTheory/integration/nonnegative-lebesgue-integral/lebesgue-integral/integral.md)
- [Fourier integral at an inverse continuous character](../../harmonic-analysis/continuous-character-fourier-integrals/fourier-integral.md)

## Proof depends on

- [Parameter derivative of an integral under a dominated derivative](../../../MeasureTheory/integration/differentiation-under-the-integral-sign/parameter-derivative-of-an-integral-under-a-dominated-derivative.md)
- [The complex exponential is holomorphic and equal to its own derivative](../../special-functions/elementary-transcendental-functions/exponentials-logarithms-and-powers/real-and-complex-exponential-functions/complex-exponential-derivative.md)
- [Fourier transforms of point masses and plane waves](fourier-duality-between-point-masses-and-characters.md): in cycle frequency the point mass at zero transforms to the constant one.
- [Fourier inversion formula](../../harmonic-analysis/fourier-transform/fourier-inv-fourier-eq.md): inversion on Schwartz tests gives the inverse on distributions. Differentiating the point mass repeatedly corresponds to multiplication by powers of the frequency; inversion and linearity give the stated span for polynomials.

## Sources

- Peter Woit, [*Notes on Distributions*](https://www.math.columbia.edu/~woit/fourier-analysis/distributions.pdf#page=14), dated April 26, 2020, §5, pp. 11–14, especially p. 14 immediately after the displayed transform of the first derivative of the delta distribution.
