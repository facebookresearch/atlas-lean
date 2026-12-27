# Fourier transform of a Gaussian-weighted function with vanishing moments

Let $u$ belong to the [space](../../../../MeasureTheory/lp-spaces/normed-and-ordered-structure-of-lp-spaces/lp-space-of-a-measure/lp.md) $L^2(\mathbb R;\mathbb C)$ and satisfy

$$
\int_{\mathbb R}\overline{u(x)}\,x^j e^{-x^2/2}\,dx=0\qquad(j=0,1,2,\ldots).
$$

Then for every real $t$,

$$
\int_{\mathbb R}\overline{u(x)}\,e^{-x^2/2}e^{itx}\,dx=0,
$$

so the [Fourier transform](../../../harmonic-analysis/continuous-character-fourier-integrals/fourier-integral.md) of $\bar u\,e^{-x^2/2}$ vanishes identically. The integrals are [Bochner integrals](../../../../MeasureTheory/integration/nonnegative-lebesgue-integral/lebesgue-integral/integral.md) with respect to [Lebesgue measure](../../../../MeasureTheory/lebesgue-measure/lebesgue-measure-on-euclidean-spaces/lebesgue-measure-on-the-real-line/lebesgue-measure.md).

## Depends on

- [The space $L^p$ of a measure](../../../../MeasureTheory/lp-spaces/normed-and-ordered-structure-of-lp-spaces/lp-space-of-a-measure/lp.md)
- [Bochner integral](../../../../MeasureTheory/integration/nonnegative-lebesgue-integral/lebesgue-integral/integral.md)
- [Fourier integral at an inverse continuous character](../../../harmonic-analysis/continuous-character-fourier-integrals/fourier-integral.md): on $\mathbb R$, the integral of the function against $e^{itx}$.
- [Lebesgue measure on the real line](../../../../MeasureTheory/lebesgue-measure/lebesgue-measure-on-euclidean-spaces/lebesgue-measure-on-the-real-line/lebesgue-measure.md)

## Proof depends on

- [Dominated convergence theorem along a countably generated filter](../../../../MeasureTheory/integration/convergence-theorems-and-modes-of-convergence/dominated-convergence-theorem/dominated-convergence-theorem-along-a-countably-generated-filter.md): the limit of the Taylor partial sums of $e^{itx}$ is taken inside the integral.

## Expansion

- Prove that for each real $t$ the integrals $\int_{\mathbb R}\overline{u(x)}\,e^{-x^2/2}\sum_{j=0}^{k}\frac{(itx)^j}{j!}\,dx$, which are $0$ by the hypothesis, converge as $k\to\infty$ to $\int_{\mathbb R}\overline{u(x)}\,e^{-x^2/2}e^{itx}\,dx$ by [dominated convergence](../../../../MeasureTheory/integration/convergence-theorems-and-modes-of-convergence/dominated-convergence-theorem/dominated-convergence-theorem-along-a-countably-generated-filter.md) (stated without proof in Teschl, 2014, §8.2, proof of Lemma 8.3, p. 211, with the sum from $j=0$ as corrected in Teschl's errata, p. 6).

## Sources

- Gerald Teschl, [*Mathematical Methods in Quantum Mechanics*](https://www.mat.univie.ac.at/~gerald/ftp/book-schroe/schroe2.pdf), 2nd ed., online edition (SHA-256 ee2cfd1c9fdc41ef5a585ef8e9657dc632f92b557aeb9c052afe5164a02a2917), read; published as AMS Graduate Studies in Mathematics 157, 2014; §8.2, proof of Lemma 8.3, p. 211, where the one-dimensional case is reduced to this Fourier transform by dominated convergence, without an integrable majorant; §1.1, (1.3), p. 43, the inner product conjugate-linear in its first argument, which is why the page conjugates $u$ where the display on p. 211 writes $\varphi(x)$.
- Gerald Teschl, [errata for the second edition](https://www.mat.univie.ac.at/~gerald/ftp/book-schroe/errata2.pdf), updated September 8, 2026 (SHA-256 5bdf2bb5505bd47d547aa1d8e8a97f9d0d05361a1bb4f7b17722ec2939425c0f), read; p. 6, the corrected first equation in the proof of Lemma 8.3 on p. 211, whose sum starts at $j=0$.
