# Angular Fourier transforms on tempered distributions

A Schwartz test on $\mathbb R^n$ is a smooth complex-valued function $\varphi$ for which each seminorm $\sup_x |x^\alpha\partial^\beta\varphi(x)|$ is finite. Give $\mathcal S(\mathbb R^n)$ the topology of these seminorms. Its continuous complex-linear dual is the space of tempered distributions. Using Lebesgue measure, put

$$
(\mathcal F\varphi)(k)=(2\pi)^{-n/2}\int e^{-ik\cdot x}\varphi(x)\,dx,\qquad
(\mathcal F^{-1}\varphi)(x)=(2\pi)^{-n/2}\int e^{ik\cdot x}\varphi(k)\,dk.
$$

For a tempered distribution $T$, the forward and inverse Fourier transforms are defined by

$$
\langle\mathcal FT,\varphi\rangle=\langle T,\mathcal F\varphi\rangle,\qquad
\langle\mathcal F^{-1}T,\varphi\rangle=\langle T,\mathcal F^{-1}\varphi\rangle.
$$

The pairing is bilinear, and a function representing a regular distribution is paired with the test using ordinary Lebesgue measure.

## Depends on

- [Schwartz functions and their seminorm topology](../tempered-distributions/definitions-and-examples/schwartz-space.md)
- [Tempered distribution](../tempered-distributions/definitions-and-examples/tempered-distribution.md)
- [Regular tempered distributions of polynomially weighted integrable functions](../tempered-distributions/definitions-and-examples/regular-tempered-distribution.md)
- [Real $n$-space with the Euclidean norm](../../function-spaces/radial-sobolev-embedding/rn.md)
- [Continuous dual of a topological module](../../../Topology/topological-modules/dual-space.md)
- [Mixed Partial](../spaces-of-test-functions/mixed-partial.md)
- [Euclidean Volume](../../../Geometry/convex-geometry/convex-bodies/symmetric-mahler-volume-bound/euclidean-volume.md)
- [Bochner integral](../../../MeasureTheory/integration/nonnegative-lebesgue-integral/lebesgue-integral/integral.md)
- [Fourier integral at an inverse continuous character](../../harmonic-analysis/continuous-character-fourier-integrals/fourier-integral.md)

## Sources

- John K. Hunter and Bruno Nachtergaele, [*Applied Analysis*, Chapter 11](https://www.math.ucdavis.edu/~hunter/book/ch11.pdf#page=20), §§11.1–11.2, Definition 11.1 and (11.3), (11.5), pp. 288–291, and Example 11.6, (11.7), p. 292; §§11.5–11.6, Definitions 11.24, 11.28 and 11.30, (11.18), (11.31)–(11.32), pp. 301, 305–306.

## Related topics

- [Fourier transform on the Schwartz space](../../harmonic-analysis/fourier-transform/fourier-transform-clm.md): the test transform in cycle frequency rather than angular frequency.
