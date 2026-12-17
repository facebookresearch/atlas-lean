# Fourier transform of a Gaussian-weighted function with vanishing moments

Let $u\in L^2(\mathbb R;\mathbb C)$ satisfy

$$
\int_{\mathbb R}\overline{u(x)}\,x^j e^{-x^2/2}\,dx=0\qquad(j=0,1,2,\ldots).
$$

Then for every real $t$,

$$
\int_{\mathbb R}\overline{u(x)}\,e^{-x^2/2}e^{itx}\,dx=0,
$$

so the Fourier transform of $\bar u\,e^{-x^2/2}$ vanishes identically. The integrals are with respect to Lebesgue measure.

## Depends on

- [The space $L^p$ of a measure](../../../../MeasureTheory/lp-spaces/normed-and-ordered-structure-of-lp-spaces/lp-space-of-a-measure/lp.md)
- [Bochner integral](../../../../MeasureTheory/integration/nonnegative-lebesgue-integral/lebesgue-integral/integral.md)

## Proof depends on

- [Dominated convergence theorem along a countably generated filter](../../../../MeasureTheory/integration/dominated-convergence-theorem/dominated-convergence-theorem-along-a-countably-generated-filter.md): the limit of the Taylor partial sums of $e^{itx}$ is taken inside the integral.

## Expansion

- Prove that for each real $t$ the integrals $\int_{\mathbb R}\overline{u(x)}\,e^{-x^2/2}\sum_{j=0}^{k}\frac{(itx)^j}{j!}\,dx$, which are $0$ by the hypothesis, converge as $k\to\infty$ to $\int_{\mathbb R}\overline{u(x)}\,e^{-x^2/2}e^{itx}\,dx$ by dominated convergence (stated without proof in Teschl, 2014, §8.2, proof of Lemma 8.3, p. 211).

## Sources

- Gerald Teschl, [*Mathematical Methods in Quantum Mechanics*](https://www.mat.univie.ac.at/~gerald/ftp/book-schroe/schroe2.pdf), 2nd ed., online edition (SHA-256 ee2cfd1c9fdc41ef5a585ef8e9657dc632f92b557aeb9c052afe5164a02a2917), read; published as AMS Graduate Studies in Mathematics 157, 2014; §8.2, proof of Lemma 8.3, p. 211, where the one-dimensional case is reduced to this Fourier transform by dominated convergence, without an integrable majorant.
