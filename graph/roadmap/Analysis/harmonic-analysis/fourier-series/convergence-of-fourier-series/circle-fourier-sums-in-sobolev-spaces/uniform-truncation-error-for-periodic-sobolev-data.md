# Uniform truncation error for periodic Sobolev data

Use Lebesgue measure on one period of $\mathbb T=\mathbb R/(2\pi\mathbb Z)$. For $f\in L^2(\mathbb T;\mathbb C)$ write $a_n=(2\pi)^{-1/2}\int_0^{2\pi}f(x)e^{-inx}\,dx$. Fix a real $s>1/2$, and suppose the homogeneous coefficient seminorm $E_s(f)=(\sum_{n\in\mathbb Z}|n|^{2s}|a_n|^2)^{1/2}$ is finite. Set $S_N(x)=(2\pi)^{-1/2}\sum_{|n|\le N}a_ne^{inx}$. These sums converge uniformly to a continuous representative of $f$. For some $C_s>0$ depending only on $s$, with this representative one has

$$\|S_N-f\|_\infty\le C_s N^{1/2-s}E_s(f)\qquad (N\ge1).$$

## Depends on

- [The space $L^p$ of a measure](../../../../../MeasureTheory/lp-spaces/normed-and-ordered-structure-of-lp-spaces/lp-space-of-a-measure/lp.md)
- [Oriented interval integral](../../../../../MeasureTheory/integration/interval-circle-and-periodic-integrals/oriented-interval-integral.md)
- [Symmetric Fourier partial sums](../fourier-partial-sum.md)
- [Extended supremum norm on a set](../../../../sequences-and-series/convergence/uniform-convergence/normal-convergence-of-series-of-functions/sup-norm-on.md)
- [Continuous map between topological spaces](../../../../../Topology/topological-spaces/continuous-map.md)

## Proof depends on

- [Cauchy–Schwarz inequality in an inner product space](../../../../hilbert-spaces/inner-product-spaces-and-their-completions/cauchy-schwarz.md): for $M>N$ apply Cauchy–Schwarz to the finite tail, pairing $|n|^s|a_n|$ with $|n|^{-s}$.
- [Riemann sums of an antitone function on a uniform mesh](../../../../sequences-and-series/convergence/convergence-tests/sum-integral-comparisons/sum-mul-le-integral-le-sum-mul-of-antito.md): on the positive indices compare $\sum_{n>N}n^{-2s}$ with $\int_N^\infty r^{-2s}\,dr$; the negative indices contribute the same tail. This gives the claimed power of $N$ and makes the partial sums uniformly Cauchy.
- [Uniform limits of continuous functions are continuous](../../../../../Topology/uniform-spaces/uniform-limit-theorem.md): once the uniformly Cauchy sums have a uniform limit, the limit is continuous (Theorem 7.9, p. 160).
- [Fourier series of a square-integrable function converge in L²](../fourier-series-converges-in-l2.md): uniform convergence on one finite period implies mean-square convergence, and the mean-square Fourier limit already represents $f$. Taking $M$ to infinity in the finite-tail bound therefore gives the estimate for that representative.

## Expansion

Attach completeness of the continuous complex-valued functions on the circle for the supremum norm, invoked at the start of the proof of Lemma 7.8 on p. 160.

## Sources

- John K. Hunter and Bruno Nachtergaele, [*Applied Analysis*, Chapter 7](https://www.math.ucdavis.edu/~hunter/book/ch7.pdf#page=12), §7.2, the weighted-coefficient definition and Lemma 7.8, (7.14), printed pp. 159–160; Theorem 7.9, p. 160.

## Related topics

- [Fourier spectral projection and interpolation estimates in periodic Sobolev spaces](../../../../numerical-analysis/quadrature-interpolation-and-differentiation/spectral-collocation-methods/fourier-spectral-approximation-in-periodic-sobolev-spaces.md): the projection error there is measured in a Sobolev seminorm rather than in the uniform norm.
- [Sup bound for Schwartz functions with high-frequency Fourier support](../../../../function-spaces/sup-norm-bounds-for-high-frequency-functions/s-sup-norm-le-rpow-mul-dot-hseminorm-of.md): this bound concerns continuous frequencies on the real line and Schwartz inputs.
