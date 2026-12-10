# Spectrum and spectral density of the free Laplacian

The negative Laplacian $H_0$ with domain $H^2(\mathbb R^n)$ in complex $L^2(\mathbb R^n)$, $n\ge1$, is self-adjoint. Its spectrum is $[0,\infty)$, all of it absolutely continuous; the singular continuous and pure point spectra are empty.

For every $u\in L^2(\mathbb R^n)$ the scalar spectral measure $\mu_u(B)=\langle u,P_{H_0}(B)u\rangle$, where $P_{H_0}$ is the spectral resolution, is absolutely continuous with respect to Lebesgue measure. With the unitary angular-frequency Fourier transform, its density is, almost everywhere,

$$
\frac{d\mu_u}{d\lambda}(\lambda)=
\begin{cases}
\displaystyle\frac{\lambda^{n/2-1}}{2}\int_{S^{n-1}}\!|\widehat u(\sqrt\lambda\,\omega)|^2\,d\sigma(\omega), & \lambda>0,\\[6pt]
0,&\lambda<0.
\end{cases}
$$

Here $d\sigma$ is surface measure on the unit sphere, not normalized to have mass one.

## Depends on

- [Fourier realization of the negative Laplacian](fourier-realization-of-the-negative-laplacian.md)
- [Densely defined Hilbert operators and their adjoints](../../spectral-theory/densely-defined-hilbert-operators-and-adjoints.md)
- [Arbitrary-Hilbert spectral resolution and measurable calculus](../../spectral-theory/unbounded-self-adjoint-and-trace-class-operators.md)
- [Projection-valued measures on a Hilbert space](../../spectral-theory/projection-valued-measures.md)
- [Absolute continuity of a vector measure with respect to another](../../../../MeasureTheory/signed-vector-measures/absolute-continuity-and-decomposition-of-vector/absolute-continuity-of-measures/absolutely-continuous.md)
- [Lebesgue decomposition of a measure](../../../../MeasureTheory/signed-vector-measures/absolute-continuity-and-decomposition-of-vector/radon-nikodym-theorem-for-signed-measures/lebesgue-decomposition-of-a-measure.md)
- [Lebesgue measure on the real line](../../../../MeasureTheory/lebesgue-measure/lebesgue-measure-on-euclidean-spaces/lebesgue-measure-on-the-real-line/lebesgue-measure.md)
- [Plancherel inner-product identity on $L^2$](../../../harmonic-analysis/time-frequency-representations/plancherel-inner-product-identity.md)

## Proof depends on

- [Fourier realization of the negative Laplacian](fourier-realization-of-the-negative-laplacian.md)
- [Spectral integration against a projection-valued measure](../../spectral-theory/spectral-integration-against-a-pvm.md)
- [Stieltjes inversion formula](../../../../Probability/high-dimensional-probability/wigner-s-semicircle-law/spectral-laws-and-dyson-bm/stieltjes-perron-inversion-and-weak-convergence.md)
- [Essential range](../multiplication-operators-on-l/essential-range.md)

## Expansion

Attach the real multiplication operator’s adjoint and resolvent (§2.2, pp. 68–69; §2.4, (2.75)–(2.77), p. 84) and the polar integration formula in arbitrary dimension (Lemma A.33, p. 326).

## Sources

- Gerald Teschl, [*Mathematical Methods in Quantum Mechanics: With Applications to Schrödinger Operators*](https://www.mat.univie.ac.at/~gerald/ftp/book-schroe/schroe2.pdf), 2nd ed., Graduate Studies in Mathematics 157, AMS, 2014, §7.3, Theorem 7.17, (7.31)–(7.34), p. 198; §3.2, (3.74)–(3.77), pp. 114–115 (spectral types); Appendix A, Lemma A.33, (A.60)–(A.61), p. 326 (surface measure).
