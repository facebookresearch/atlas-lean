# Oscillating sines converge weakly but not in norm

In $L^2([0,1])$ with Lebesgue measure, put $f_n(x)=\sin(n\pi x)$ for positive integers $n$. For every $g\in L^2([0,1])$,

$$
 \int_0^1 g(x)\sin(n\pi x)\,dx\longrightarrow0.
$$

Thus $f_n$ converges weakly to zero, but it does not converge to zero in norm: $\|f_n\|_2=1/\sqrt2$ for every $n$.

## Depends on

- [Hilbert space](../../../../hilbert-spaces/inner-product-spaces-and-their-completions/hilbert-space.md)
- [The space $L^p$ of a measure](../../../../../MeasureTheory/lp-spaces/normed-and-ordered-structure-of-lp-spaces/lp-space-of-a-measure/lp.md)
- [Lebesgue measure on the real line](../../../../../MeasureTheory/lebesgue-measure/lebesgue-measure-on-euclidean-spaces/lebesgue-measure-on-the-real-line/lebesgue-measure.md)
- [Bochner integral](../../../../../MeasureTheory/integration/nonnegative-lebesgue-integral/lebesgue-integral/integral.md)

## Proof depends on

- [Riemann–Lebesgue lemma on an interval](../../../../harmonic-analysis/fourier-series/riemann-lebesgue-lemma/tendsto-fourier-coeff-on-cofinite.md): the sine pairing is a difference of Fourier coefficients, using a period-two interval and extending the test by zero.
- [Fourier coefficients along an orthonormal sequence tend to $0$](../../../../hilbert-spaces/weak-convergence-of-orthonormal-sequences/tendsto-inner-at-top-zero.md): the equivalent orthonormal-sequence argument uses the normalized Fourier sine functions.

## Expansion

Attach the interval sine orthogonality and normalization used in the Fourier sine interpretation of Example 8.43, pp. 206–207.

## Sources

- John K. Hunter and Bruno Nachtergaele, [*Applied Analysis*, Chapter 8](https://www.math.ucdavis.edu/~hunter/book/ch8.pdf#page=20), §8.6, Example 8.43, pp. 206–207; see also [Chapter 5](https://www.math.ucdavis.edu/~hunter/book/ch5.pdf#page=22), §5.5, Example 5.47, pp. 111–112.
