# Fourier multiplier on its maximal $L^2$ domain

Let $m:\mathbb R^n\to\mathbb C$ be measurable, where $n\ge1$. Use the unitary Fourier transform $\mathcal F$ on complex $L^2(\mathbb R^n)$ with Lebesgue measure: on Schwartz functions its convention is

$$
\widehat u(\xi)=(2\pi)^{-n/2}\int_{\mathbb R^n}e^{-ix\cdot\xi}u(x)\,dx.
$$

The Fourier multiplier $T_m$ is the operator obtained by conjugating multiplication by $m$ with $\mathcal F$. Its domain and action are

$$
D(T_m)=\{u\in L^2(\mathbb R^n):m\widehat u\in L^2(\mathbb R^n)\},\qquad
T_m u=\mathcal F^{-1}(m\widehat u).
$$

## Depends on

- [Euclidean space $\mathbb{R}^n$](../../../function-spaces/sobolev-embedding-theorem/e.md)
- [The space $L^p$ of a measure](../../../../MeasureTheory/lp-spaces/normed-and-ordered-structure-of-lp-spaces/lp-space-of-a-measure/lp.md)
- [Measurable function](../../../../MeasureTheory/measurable-spaces/measurable-spaces-and-measurable-functions/measurable-functions/measurable.md)
- [Fourier transform on the Schwartz space](../../../harmonic-analysis/fourier-transform/fourier-transform-clm.md)
- [Plancherel inner-product identity on $L^2$](../../../harmonic-analysis/time-frequency-representations/plancherel-inner-product-identity.md)
- [Multiplication representation of a self-adjoint operator on a separable Hilbert space](../../spectral-theory/spectral-measures-and-integrals/separable-unbounded-spectral-multiplication.md)

## Sources

- Gerald Teschl, [*Mathematical Methods in Quantum Mechanics: With Applications to Schrödinger Operators*](https://www.mat.univie.ac.at/~gerald/ftp/book-schroe/schroe2.pdf), 2nd ed., Graduate Studies in Mathematics 157, AMS, 2014, §7.3, (7.35) and the paragraph introducing it, p. 198; §2.2, (2.22), p. 68 (multiplication domain); §7.1, (7.3), p. 187, and Theorem 7.5, p. 190 (normalization and extension).
