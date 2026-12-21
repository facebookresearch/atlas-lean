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

- [The sine Hilbert basis of $L^2((0, 1))$](../../../../ordinary-differential-equations/boundary-value-problems-and-sturm-theory/green-s-operator-of-the-dirichlet-laplacian-on-0/sine-hilbert-basis.md): its real basis vectors are represented by the normalized interval sines.
- [Fourier coefficients along an orthonormal sequence tend to $0$](../../../../hilbert-spaces/weak-convergence-of-orthonormal-sequences/tendsto-inner-at-top-zero.md): Apply this to the normalized sines, testing real and imaginary parts separately for a complex test.

## Sources

- John K. Hunter and Bruno Nachtergaele, [*Applied Analysis*, §8.6, Example 8.43, pp. 206–207](https://www.math.ucdavis.edu/~hunter/book/ch8.pdf#page=20), for the $L^2$ sine example, its norm and the coordinate interpretation. [Example 5.47, pp. 111–112](https://www.math.ucdavis.edu/~hunter/book/ch5.pdf#page=22), works with continuous tests. The normalized unit-interval eigenfunctions are given in [Theorem 10.30 and Example 10.31, pp. 268, 271](https://www.math.ucdavis.edu/~hunter/book/ch10.pdf#page=28). The general orthonormal-sequence claim is posed as an exercise in [Exercise 8.18, p. 214](https://www.math.ucdavis.edu/~hunter/book/ch8.pdf#page=28).
