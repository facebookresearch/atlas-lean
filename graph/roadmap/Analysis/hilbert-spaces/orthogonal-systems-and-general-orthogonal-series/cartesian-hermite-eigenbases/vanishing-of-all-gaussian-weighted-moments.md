# Vanishing of all Gaussian-weighted moments

Let $u\in L^2(\mathbb R;\mathbb C)$. If

$$
\int_{\mathbb R}\overline{u(x)}\,x^j e^{-x^2/2}\,dx=0\qquad(j=0,1,2,\ldots),
$$

then $u=0$ almost everywhere. The integrals here are with respect to Lebesgue measure.

## Depends on

- [The space $L^p$ of a measure](../../../../MeasureTheory/lp-spaces/normed-and-ordered-structure-of-lp-spaces/lp-space-of-a-measure/lp.md)
- [Multi-index monomial](../../../harmonic-analysis/integral-transforms/hausdorff-moment-problem/monomial-2.md)
- [Bochner integral](../../../../MeasureTheory/integration/nonnegative-lebesgue-integral/lebesgue-integral/integral.md)

## Proof depends on

- [Cauchy–Schwarz inequality in an inner product space](../../inner-product-spaces-and-their-completions/cauchy-schwarz.md)
- [Dominated convergence theorem along a countably generated filter](../../../../MeasureTheory/integration/convergence-theorems-and-modes-of-convergence/dominated-convergence-theorem/dominated-convergence-theorem-along-a-countably-generated-filter.md)
- [The L² Fourier transform agrees with the Fourier integral on L¹ ∩ L²](../../../harmonic-analysis/fourier-transform/the-l2-fourier-transform-agrees-with-the-fourier-integral-on-l1-cap-l2.md)
- [Fourier transform of a Gaussian-weighted function with vanishing moments](gaussian-weighted-fourier-transform-with-vanishing-moments.md)

## Expansion

Attach an integrable bound for the exponential Taylor sums at each fixed frequency to justify the dominated-convergence step. Teschl invokes dominated convergence and concludes that the Fourier transform of the Gaussian-weighted function vanishes in the one-dimensional proof of Lemma 8.3 (§8.2, p. 211); he does not give a majorant there.

## Sources

- Gerald Teschl, [*Mathematical Methods in Quantum Mechanics: With Applications to Schrödinger Operators*](https://www.mat.univie.ac.at/~gerald/ftp/book-schroe/schroe2.pdf#page=223), 2nd ed., AMS Graduate Studies in Mathematics 157, §8.2, p. 211, one-dimensional orthogonality argument in the proof of Lemma 8.3, with the monomials from (8.22), p. 210; §7.1, pp. 190–191, Lemmas 7.6–7.7 for Fourier uniqueness.
