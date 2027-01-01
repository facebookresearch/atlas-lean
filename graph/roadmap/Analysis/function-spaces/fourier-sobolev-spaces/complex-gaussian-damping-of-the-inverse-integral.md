# Complex Gaussian damping of the inverse Fourier integral

Let $n\ge 1$ be an integer and let $f:\mathbb R^n\to\mathbb C$ be Lebesgue integrable. Use the Euclidean inner product and norm, and write $i$ for the imaginary unit. For $\xi\in\mathbb R^n$ put

$$
\widehat f(\xi)=(2\pi)^{-n/2}\int_{\mathbb R^n}e^{-iy\cdot\xi}f(y)\,dy.
$$

For every $z\in\mathbb C$ with $\operatorname{Re}z>0$ and every $x\in\mathbb R^n$, both integrals below converge absolutely and

$$
(2\pi)^{-n/2}\int_{\mathbb R^n} e^{ix\cdot\xi-z|\xi|^2/2}\widehat f(\xi)\,d\xi
= (2\pi z)^{-n/2}\int_{\mathbb R^n}e^{-|x-y|^2/(2z)}f(y)\,dy.
$$

All integrals use Lebesgue measure. The power of $2\pi z$ uses the principal logarithm. No integrability assumption on $\widehat f$ is needed.

## Depends on

- [Real $n$-space with the Euclidean norm](../radial-sobolev-embedding/rn.md)
- [Euclidean volume](../../../Geometry/convex-geometry/convex-bodies/symmetric-mahler-volume-bound/euclidean-volume.md)
- [The space $L^p$ of a measure](../../../MeasureTheory/lp-spaces/normed-and-ordered-structure-of-lp-spaces/lp-space-of-a-measure/lp.md)
- [Bochner integral](../../../MeasureTheory/integration/nonnegative-lebesgue-integral/lebesgue-integral/integral.md)
- [The character-weighted Fourier integral](../../harmonic-analysis/fourier-transform/fourier-integral-for-a-bilinear-pairing/the-character-weighted-fourier-integral.md)
- [A single-valued power for complex arguments](../../special-functions/elementary-transcendental-functions/exponentials-logarithms-and-powers/complex-powers-on-the-principal-branch/a-single-valued-power-for-complex-arguments.md)

## Proof depends on

- [Modulus of the complex exponential](../../special-functions/elementary-transcendental-functions/exponentials-logarithms-and-powers/real-and-complex-exponential-functions/modulus-of-the-complex-exponential.md)
- [Gaussian integral](../../real-functions/integration/elementary-derivatives-and-integrals/integrable-and-integral-gaussian.md)
- [Tonelli's theorem for iterated integrals](../../../MeasureTheory/integration/product-measures-and-iterated-integrals/iterated-integrals/lintegral-lintegral-swap.md)
- [Fubini's theorem for iterated integrals](../../../MeasureTheory/integration/product-measures-and-iterated-integrals/iterated-integrals/integral-integral-swap.md)
- [Fourier transform of a Gaussian on a real inner product space](../../harmonic-analysis/time-frequency-representations/gaussian-fourier-transform.md)

## Sources

- The identity and absolute convergence are derived here.
- For the Gaussian and Fourier conventions only: Gerald Teschl, [*Mathematical Methods in Quantum Mechanics*](https://www.mat.univie.ac.at/~gerald/ftp/book-schroe/schroe2.pdf), 2nd ed., AMS, Graduate Studies in Mathematics 157, 2014, §7.1, Lemma 7.3, (7.8), p. 188 (not read; unverified).
