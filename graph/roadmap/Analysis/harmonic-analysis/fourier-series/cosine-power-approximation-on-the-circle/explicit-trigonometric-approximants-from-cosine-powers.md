# Explicit trigonometric approximants from cosine powers

Let $f$ be a continuous complex function on $\mathbb T=\mathbb R/(2\pi\mathbb Z)$. For the kernels $K_n(x)=c_n(1+\cos x)^n$, the functions

$$
T_nf(x)=\int_{-\pi}^{\pi}K_n(y)f(x-y)\,dy
$$

are trigonometric polynomials: $T_nf(x)=\sum_{k=-n}^n b_{n,k}e^{ikx}$, where

$$
b_{n,k}=2^{-n}c_n\binom{2n}{n+k}\int_{-\pi}^{\pi}e^{-iky}f(y)\,dy.
$$

Moreover $\sup_{x\in\mathbb T}|T_nf(x)-f(x)|\to0$. Thus every continuous function on the circle is a uniform limit of these finite trigonometric sums.

## Depends on

- [Normalized powers of one plus cosine](normalized-powers-of-one-plus-cosine.md)
- [The circle $\mathbb{R}/2\pi\mathbb{Z}$](../fourier-coefficients/convolutions-and-translates-on-the-circle/t.md)
- [Continuous map between topological spaces](../../../../Topology/topological-spaces/continuous-map.md)
- [Bochner integral](../../../../MeasureTheory/integration/nonnegative-lebesgue-integral/lebesgue-integral/integral.md): linearity lets the integral pass through the finite mode sum on p. 152.

## Proof depends on

- [Vanishing tails of the cosine-power kernels](vanishing-tails-of-the-cosine-power-kernels.md)
- [Nonnegativity and unit mass of the cosine-power kernels](unit-mass-of-the-cosine-power-kernels.md)
- [Uniform convergence of convolutions with a positive approximate identity](uniform-convergence-of-circle-convolutions.md)
- [Binomial modes of the cosine-power kernel](binomial-modes-of-the-cosine-power-kernel.md)
- [Convolution of a function with a Fourier character](../summability-kernels/fej-r-kernel-and-fej-r-s-theorem/fourier-integral-convolution.md): the single-character identity uses Haar probability; multiplying both sides by $2\pi$ converts it to length measure.

## Sources

- John K. Hunter and Bruno Nachtergaele, [*Applied Analysis*, Chapter 7](https://www.math.ucdavis.edu/~hunter/book/ch7.pdf#page=5), World Scientific, §7.1, Theorem 7.3 and its proof, pp. 152–153, including the formula for the polynomial coefficients on p. 153; convolution (7.2), p. 150.
