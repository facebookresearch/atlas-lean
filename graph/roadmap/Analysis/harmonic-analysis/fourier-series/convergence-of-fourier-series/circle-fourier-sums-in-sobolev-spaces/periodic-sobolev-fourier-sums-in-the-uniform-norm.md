# Uniform truncation error for periodic Sobolev data

Use Lebesgue measure on one period of $\mathbb T=\mathbb R/(2\pi\mathbb Z)$. For $f\in L^2(\mathbb T;\mathbb C)$ write $a_n=(2\pi)^{-1/2}\int_0^{2\pi}f(x)e^{-inx}\,dx$. Fix a real $s>1/2$, and suppose the homogeneous coefficient seminorm $E_s(f)=(\sum_{n\in\mathbb Z}|n|^{2s}|a_n|^2)^{1/2}$ is finite. Set $S_N(x)=(2\pi)^{-1/2}\sum_{|n|\le N}a_ne^{inx}$. These sums converge uniformly to a continuous representative of $f$. For some $C_s>0$ depending only on $s$, with this representative one has

$$\|S_N-f\|_\infty\le C_s N^{1/2-s}E_s(f)\qquad (N\ge1).$$

## Depends on

- [The space $L^p$ of a measure](../../../../../MeasureTheory/lp-spaces/normed-and-ordered-structure-of-lp-spaces/lp-space-of-a-measure/lp.md)
- [Oriented interval integral](../../../../../MeasureTheory/integration/interval-circle-and-periodic-integrals/oriented-interval-integral.md)
- [Symmetric Fourier partial sums](../fourier-partial-sum.md)
- [Extended supremum norm on a set](../../../../sequences-and-series/convergence/uniform-convergence/normal-convergence-of-series-of-functions/sup-norm-on.md)
- [Continuous map between topological spaces](../../../../../Topology/topological-spaces/continuous-map.md)
- [A weighted bound for a finite Fourier tail on the circle](weighted-bound-for-a-finite-fourier-tail.md)

## Proof depends on

- [Riemann sums of an antitone function on a uniform mesh](../../../../sequences-and-series/convergence/convergence-tests/sum-integral-comparisons/sum-mul-le-integral-le-sum-mul-of-antito.md): the positive and negative frequencies each give one right sum for $r^{-2s}$ on $[N,M]$.
- [Integral of a derivative on an ordered interval](../../../../real-functions/integration/integral-of-a-derivative-on-an-ordered-interval.md): the power integral on $[N,M]$.
- [Completeness of the complex scalars](../../../../banach-spaces/normed-spaces/two-norms-on-continuous-functions/uniform-cauchy-limits-in-the-maximum-norm/complex-completeness.md): the complete target for the partial sums.
- [Existence of a uniform limit from supremum errors](../../../../sequences-and-series/convergence/uniform-convergence/uniform-norm-convergence/exists-uniform-limit-iff-tendsto-sup-nor.md): the Cauchy criterion on the whole circle.
- [Uniform limits of continuous functions are continuous](../../../../../Topology/uniform-spaces/uniform-limit-theorem.md): together these are the supremum-norm completeness step for $C(\mathbb T;\mathbb C)$ in Lemma 7.8.
- [Monotonicity of the integral of integrable functions](../../../../../MeasureTheory/integration/nonnegative-lebesgue-integral/lebesgue-integral/integral-mono.md): comparison of the squared error with its uniform bound.
- [Integral of a constant](../../../../../MeasureTheory/integration/nonnegative-lebesgue-integral/lebesgue-integral/integral-const.md): integration of that bound over one period.
- [Normalized Haar measure on the additive circle](../../fourier-basis-of-the-circle/normalized-haar.md): the measure conversion `AddCircle.volume_eq_smul_haarAddCircle` with period $2\pi$, so $d\mu=dx/(2\pi)$.
- [Fourier coefficient on the additive circle](../../fourier-basis-of-the-circle/coefficient.md): the interval formula `fourierCoeff_eq_intervalIntegral` with starting point $0$ gives the Haar coefficient $a_n/\sqrt{2\pi}$ of $e^{inx}$ in $S_N$.
- [Fourier series of a square-integrable function converge in L²](../fourier-series-converges-in-l2.md): the mean-square limit for Haar probability, with the symmetric index sets $\{-N,\ldots,N\}$ exhausting the integers.
- [Uniqueness of a Hausdorff limit](../../../../sequences-and-series/limits-of-real-sequences/unique-limit.md): identification of the continuous representative in $L^2$.

## Sources

- John K. Hunter and Bruno Nachtergaele, *Applied Analysis*, World Scientific, 2001, [Chapter 7](https://www.math.ucdavis.edu/~hunter/book/ch7.pdf#page=12), §7.1, pp. 149–150, (7.1) (basis normalization and uniform versus mean-square convergence), [p. 153](https://www.math.ucdavis.edu/~hunter/book/ch7.pdf#page=6) (coefficient formula and symmetric mean-square convergence); §7.2, pp. 159–160, weighted coefficients, Lemma 7.8 and (7.14) (estimate with an unspecified constant), and Theorem 7.9, p. 160 (continuity).
- Mathlib, [volume as a multiple of Haar probability](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/Analysis/Fourier/AddCircle.lean#L91-L93) and [the coefficient as an interval integral](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/Analysis/Fourier/AddCircle.lean#L301-L308).
- The same book, [§5.1, Example 5.3, p. 92](https://www.math.ucdavis.edu/~hunter/book/ch5.pdf#page=3), for the compact-domain completeness statement used at the start of the proof of Lemma 7.8, p. 160.

## Related topics

- [Fourier spectral projection and interpolation estimates in periodic Sobolev spaces](../../../../numerical-analysis/quadrature-interpolation-and-differentiation/spectral-collocation-methods/fourier-spectral-approximation-in-periodic-sobolev-spaces.md): the projection error there is measured in a Sobolev seminorm rather than in the uniform norm.
- [Sup bound for Schwartz functions with high-frequency Fourier support](../../../../function-spaces/sup-norm-bounds-for-high-frequency-functions/s-sup-norm-le-rpow-mul-dot-hseminorm-of.md): this bound concerns continuous frequencies on the real line and Schwartz inputs.
