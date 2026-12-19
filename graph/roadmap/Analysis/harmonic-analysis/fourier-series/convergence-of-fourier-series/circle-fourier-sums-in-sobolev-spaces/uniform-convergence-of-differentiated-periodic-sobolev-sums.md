# Uniform convergence of differentiated periodic Sobolev sums

Use Lebesgue measure on one period of $\mathbb T=\mathbb R/(2\pi\mathbb Z)$. For $f\in L^2(\mathbb T;\mathbb C)$ write $a_n=(2\pi)^{-1/2}\int_0^{2\pi}f(x)e^{-inx}\,dx$. Let $j\ge0$ be an integer. If $\sum_n|n|^{2s}|a_n|^2<\infty$ for a real $s>j+1/2$, then for each integer $q$ with $0\le q\le j$ the sums

$$ (2\pi)^{-1/2}\sum_{|n|\le N}(in)^q a_n e^{inx} $$

converge uniformly as $N\to\infty$. Here the factor is one for $q=0$. The limits are the successive classical derivatives, through order $j$, of a $C^j$ representative of $f$.

## Depends on

- [The space $L^p$ of a measure](../../../../../MeasureTheory/lp-spaces/normed-and-ordered-structure-of-lp-spaces/lp-space-of-a-measure/lp.md)
- [Symmetric Fourier partial sums](../fourier-partial-sum.md)
- [Continuous differentiability on a set](../../../../calculus-in-normed-spaces/smooth-maps/continuous-differentiability-on-a-set.md)
- [Oriented interval integral](../../../../../MeasureTheory/integration/interval-circle-and-periodic-integrals/oriented-interval-integral.md)

## Proof depends on

- [Bounded test criterion for a weak derivative on the circle](bounded-test-criterion-for-a-weak-derivative-on-the-circle.md): identifies the weak derivative tested by the trigonometric polynomials.
- [Interchange of limits and derivatives at interior points](../../../../real-functions/differential-calculus/interchange-of-limits-and-derivatives/has-deriv-at-of-tendsto-uniformly-on-icc.md): apply on intervals to the real and imaginary parts of the symmetric partial sums.
- [Uniform truncation error for periodic Sobolev data](uniform-truncation-error-for-periodic-sobolev-data.md): apply Lemma 7.8 at the remaining order $s-q>1/2$ to the Fourier coefficients of the $q$th derivative.

## Sources

- John K. Hunter and Bruno Nachtergaele, [*Applied Analysis*, Chapter 7](https://www.math.ucdavis.edu/~hunter/book/ch7.pdf#page=13), §7.2, the one-dimensional derivative-series conclusion in the paragraph immediately after Theorem 7.9, printed p. 160; see (7.12), p. 157, and Lemma 7.8, pp. 159–160. The compact-interval verification is separate from the paragraph in the book.
