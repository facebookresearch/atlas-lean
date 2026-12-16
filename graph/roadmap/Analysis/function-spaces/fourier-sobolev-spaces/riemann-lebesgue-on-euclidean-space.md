# Riemann–Lebesgue lemma on $\mathbb R^n$

The map from complex $L^1(\mathbb R^n)$ given by

$$
u\longmapsto \widehat u,\qquad
\widehat u(\xi)=(2\pi)^{-n/2}\int_{\mathbb R^n}u(x)e^{-ix\cdot\xi}\,dx,
$$

is an injective bounded linear map into $C_\infty(\mathbb R^n)$. Its supremum norm estimate is $\|\widehat u\|_\infty\le (2\pi)^{-n/2}\|u\|_1$.

## Depends on

- [The spaces $C_\infty^k(\mathbb R^n)$](derivatives-vanishing-at-infinity.md)
- [The space $L^p$ of a measure](../../../MeasureTheory/lp-spaces/normed-and-ordered-structure-of-lp-spaces/lp-space-of-a-measure/lp.md)
- [Lebesgue integral](../../../MeasureTheory/integration/nonnegative-lebesgue-integral/lebesgue-integral/lebesgue-integral.md)
- [Fourier integral at an inverse continuous character](../../harmonic-analysis/continuous-character-fourier-integrals/fourier-integral.md)
- [Bounded linear operator between normed spaces, and its operator norm](../../operator-theory/bounded-operators/operator-norms-open-mapping-uniform-boundedness/bounded-linear-operator.md)

## Proof depends on

- [Smooth compactly supported functions are dense in $L^p$](../../../MeasureTheory/lp-spaces/density-of-smooth-functions-in-l/dense-has-compact-support-cont-diff.md)
- [Schwartz space](../../distributions/schwartz-space/README.md)
- [Fourier transform on the Schwartz space](../../harmonic-analysis/fourier-transform/fourier-transform-clm.md)
- [Fourier inversion formula](../../harmonic-analysis/fourier-transform/fourier-inv-fourier-eq.md)
- [L¹ integral upper bound of a character Fourier value](../../harmonic-analysis/continuous-character-fourier-integrals/norm-fourier-integral-le-integral-norm.md)
- [Fubini's theorem for iterated integrals](../../../MeasureTheory/integration/product-measures-and-iterated-integrals/iterated-integrals/integral-integral-swap.md)
- [Schwartz functions are dense in $L^1(\mathbb R^n)$](schwartz-density-in-l1.md)
- [Completeness of continuous functions vanishing at infinity](../../banach-spaces/interpolation-of-banach-couples/complex-interpolation/vanishing-functions-completeness.md)
- [Vanishing after every compactly supported smooth test](../../distributions/smooth-tests-detect-almost-everywhere-vanishing/vanishing-after-every-compactly-supported-smooth.md): a locally integrable function that is zero against every smooth compactly supported function is zero almost everywhere

## Expansion

- Prove that every function in complex $L^1(\mathbb R^n)$ is integrable on a neighbourhood of every point (used without proof in Teschl, 2014, §7.1, proof of Lemma 7.7, p. 191).

## Sources

- Gerald Teschl, [*Mathematical Methods in Quantum Mechanics*](https://www.mat.univie.ac.at/~gerald/ftp/book-schroe/schroe2.pdf), 2nd ed., AMS, Graduate Studies in Mathematics 157, §7.1, Lemma 7.7, (7.13), p. 191; (7.3), p. 187.

## Related topics

- [Riemann–Lebesgue lemma on the circle](../../harmonic-analysis/fourier-series/fourier-coefficients/riemann-lebesgue-lemma/tendsto-fourier-coeff-cofinite.md)
