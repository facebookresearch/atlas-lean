# Vanishing tails of the cosine-power kernels

The normalized cosine-power kernels $K_n(x)=c_n(1+\cos x)^n$ have vanishing tails on $\mathbb T$: their integrals outside any fixed neighborhood of the zero class tend to zero, although the kernels need not vanish outside that neighborhood.

Representing $\mathbb T$ by $[-\pi,\pi]$ with the endpoints identified, for every real $\delta>0$,

$$
\lim_{n\to\infty}\int_{\{x\in[-\pi,\pi]:\,|x|\ge\delta\}} K_n(x)\,dx=0.
$$

Here $n$ runs through the positive integers, $\mathbb T=\mathbb R/(2\pi\mathbb Z)$, $dx$ is ordinary length and $c_n$ is the reciprocal of the integral of $(1+\cos x)^n$ over $[-\pi,\pi]$.

## Depends on

- [Normalized powers of one plus cosine](normalized-powers-of-one-plus-cosine.md)
- [The circle $\mathbb R/(2\pi\mathbb Z)$](../fourier-coefficients/convolutions-and-translates-on-the-circle/t.md)
- [Lebesgue measure on the real line](../../../../MeasureTheory/lebesgue-measure/lebesgue-measure-on-euclidean-spaces/lebesgue-measure-on-the-real-line/lebesgue-measure.md)
- [Bochner integral](../../../../MeasureTheory/integration/nonnegative-lebesgue-integral/lebesgue-integral/integral.md)

## Proof depends on

- [Bounds for the real cosine](bounds-for-real-cosine.md)
- [The unique maximum of cosine near zero](cosine-equals-one-near-zero.md)
- [Integrability of a continuous function on a compact set](integrability-on-a-compact-set.md)
- [Integrability after an indicator cutoff](integrability-after-an-indicator-cutoff.md)
- [Integrals against normalized powers at a unique maximum](normalized-powers-at-a-unique-maximum.md)
- [Integrating an indicator cutoff over a set](integrating-an-indicator-cutoff.md)
- [Homogeneity of the integral](../../../../MeasureTheory/integration/nonnegative-lebesgue-integral/additivity-of-the-integral/integral-smul.md)

## Sources

- Hunter and Nachtergaele's textbook *Applied Analysis* (World Scientific, 2001) uses this limit when it proves Theorem 7.3, p. 152, and leaves its verification to the reader as Exercise 7.1(a), p. 182. It is condition (7.5) of Definition 7.1 there, p. 151 (not read; unverified).
- Mathlib, [integrals of powers at a unique maximum](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/MeasureTheory/Integral/PeakFunction.lean#L350-L365), for the general limit with an integrable test function continuous at the maximum.
