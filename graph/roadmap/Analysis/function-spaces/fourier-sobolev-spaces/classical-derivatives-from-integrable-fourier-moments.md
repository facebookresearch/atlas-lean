# Classical derivatives from integrable Fourier moments

Let $k$ be a nonnegative integer and let $u$ belong to $L^1(\mathbb R^n)$ or to $L^2(\mathbb R^n)$, with complex values. In either case suppose

$$
\int_{\mathbb R^n}(1+|\xi|^k)|\widehat u(\xi)|\,d\xi<\infty.
$$

Then $u$ has a representative $v\in C_\infty^k(\mathbb R^n)$. With the forward kernel $(2\pi)^{-n/2}e^{-ix\cdot\xi}$, its classical derivatives are given, for $|\alpha|\le k$, by

$$
\partial^\alpha v(x)=(2\pi)^{-n/2}\int_{\mathbb R^n} e^{ix\cdot\xi}(i\xi)^\alpha\widehat u(\xi)\,d\xi,
\qquad (i\xi)^\alpha=\prod_{j=1}^n(i\xi_j)^{\alpha_j}.
$$

## Depends on

- [The spaces $C_\infty^k(\mathbb R^n)$](derivatives-vanishing-at-infinity.md)
- [The space $L^p$ of a measure](../../../MeasureTheory/lp-spaces/normed-and-ordered-structure-of-lp-spaces/lp-space-of-a-measure/lp.md)
- [Lebesgue integral](../../../MeasureTheory/integration/nonnegative-lebesgue-integral/lebesgue-integral/lebesgue-integral.md)
- [Mixed Partial](../../distributions/spaces-of-test-functions/mixed-partial.md)
- [Plancherel inner-product identity on $L^2$](../../harmonic-analysis/time-frequency-representations/plancherel-inner-product-identity.md)
- [Fourier integral at an inverse continuous character](../../harmonic-analysis/continuous-character-fourier-integrals/fourier-integral.md)

## Proof depends on

- [Riemann–Lebesgue lemma on $\mathbb R^n$](riemann-lebesgue-on-euclidean-space.md)
- [Parameter derivative of an integral under a dominated derivative](../../../MeasureTheory/integration/differentiation-under-the-integral-sign/parameter-derivative-of-an-integral-under-a-dominated-derivative.md)
- [L¹ ∩ L² agreement for the Fourier transform in arbitrary dimension](l1-cap-l2-agreement-in-arbitrary-dimension.md)
- [Almost-everywhere inversion when a function and its transform are integrable](almost-everywhere-inversion-for-integrable-pairs.md)


## Sources

- Gerald Teschl, [*Mathematical Methods in Quantum Mechanics*](https://www.mat.univie.ac.at/~gerald/ftp/book-schroe/schroe2.pdf), 2nd ed., AMS, Graduate Studies in Mathematics 157, §7.2, Lemma 7.13, (7.25) and its proof, p. 196; §7.1, Lemma 7.6, p. 190 and inversion after Lemma 7.7, p. 191.

## Related topics

- [The L² Fourier transform agrees with the Fourier integral on L¹ ∩ L²](../../harmonic-analysis/fourier-transform/the-l2-fourier-transform-agrees-with-the-fourier-integral-on-l1-cap-l2.md)
