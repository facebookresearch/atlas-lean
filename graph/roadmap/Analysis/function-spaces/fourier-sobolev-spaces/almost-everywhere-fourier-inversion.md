# Almost-everywhere Fourier inversion for integrable pairs

Let $n\ge 1$ be an integer. On $\mathbb R^n$ use the Euclidean inner product and Lebesgue measure. Let $f:\mathbb R^n\to\mathbb C$ be integrable and define its Fourier transform for $\xi\in\mathbb R^n$ by

$$
\widehat f(\xi)=(2\pi)^{-n/2}\int_{\mathbb R^n} e^{-iy\cdot\xi}f(y)\,dy,
$$

where $i$ is the imaginary unit. If $\widehat f\in L^1(\mathbb R^n)$, then for Lebesgue-almost every $x\in\mathbb R^n$,

$$
f(x)=(2\pi)^{-n/2}\int_{\mathbb R^n} e^{ix\cdot\xi}\widehat f(\xi)\,d\xi.
$$

## Depends on

- [Real $n$-space with the Euclidean norm](../radial-sobolev-embedding/rn.md)
- [Euclidean volume](../../../Geometry/convex-geometry/convex-bodies/symmetric-mahler-volume-bound/euclidean-volume.md)
- [The space $L^p$ of a measure](../../../MeasureTheory/lp-spaces/normed-and-ordered-structure-of-lp-spaces/lp-space-of-a-measure/lp.md)
- [Bochner integral](../../../MeasureTheory/integration/nonnegative-lebesgue-integral/lebesgue-integral/integral.md)
- [The character-weighted Fourier integral](../../harmonic-analysis/fourier-transform/fourier-integral-for-a-bilinear-pairing/the-character-weighted-fourier-integral.md)
- [Almost everywhere](../../../MeasureTheory/measures/measures-and-countable-additivity/measures/ae.md)

## Proof depends on

- [Complex Gaussian damping of the inverse Fourier integral](complex-gaussian-damping-of-the-inverse-integral.md)
- [Almost-everywhere convergence of Gaussian averages](almost-everywhere-convergence-of-gaussian-averages.md)
- [Change of variables on an injective differentiable image](../../real-functions/multivariable-calculus/integration-in-several-variables/change-of-variables-on-an-injective-differentiable-image.md)
- [Dominated convergence theorem along a countably generated filter](../../../MeasureTheory/integration/convergence-theorems-and-modes-of-convergence/dominated-convergence-theorem/dominated-convergence-theorem-along-a-countably-generated-filter.md)

## Sources

- Gerald Teschl, [*Mathematical Methods in Quantum Mechanics*](https://www.mat.univie.ac.at/~gerald/ftp/book-schroe/schroe2.pdf), 2nd ed., AMS, Graduate Studies in Mathematics 157, §7.1, paragraph after Lemma 7.7, p.191; Theorem 7.4, p.189.

## Related topics

- [Fourier inversion for continuous functions with the $2\pi$ phase convention](../../harmonic-analysis/fourier-transform/fourier-inv-fourier-eq.md)
- [Riemann–Lebesgue lemma on $\mathbb R^n$](riemann-lebesgue-on-euclidean-space.md)
- [Classical derivatives from integrable Fourier moments](classical-derivatives-from-integrable-fourier-moments.md)
