# A weighted bound for a finite Fourier tail on the circle

Use Lebesgue measure on $\mathbb T=\mathbb R/(2\pi\mathbb Z)$. Let $f\in L^2(\mathbb T;\mathbb C)$ have Fourier coefficients and symmetric sums

$$
a_n=\frac{1}{\sqrt{2\pi}}\int_0^{2\pi}f(x)e^{-inx}\,dx,
\qquad S_j(x)=\frac{1}{\sqrt{2\pi}}\sum_{|n|\le j}a_ne^{inx}
\quad (n\in\mathbb Z,\ j\ge0\text{ an integer}).
$$

Suppose $s>1/2$ is real and $\sum_{n\in\mathbb Z}|n|^{2s}|a_n|^2<\infty$. For integers $1\le N<M$, put $F=\{n\in\mathbb Z:N<|n|\le M\}$. With the supremum taken over the circle,

$$
\|S_N-S_M\|_\infty
\le \frac{1}{\sqrt{2\pi}}
\left(\sum_{n\in F}|n|^{2s}|a_n|^2\right)^{1/2}
\left(\sum_{n\in F}|n|^{-2s}\right)^{1/2}.
$$

## Depends on

- [The circle $\mathbb{R}/2\pi\mathbb{Z}$](../../fourier-coefficients/convolutions-and-translates-on-the-circle/t.md)
- [The space $L^p$ of a measure](../../../../../MeasureTheory/lp-spaces/normed-and-ordered-structure-of-lp-spaces/lp-space-of-a-measure/lp.md)
- [Oriented interval integral](../../../../../MeasureTheory/integration/interval-circle-and-periodic-integrals/oriented-interval-integral.md)
- [Symmetric Fourier partial sums](../fourier-partial-sum.md): the coefficient of $e^{inx}$ is $a_n/\sqrt{2\pi}$.
- [Extended supremum norm on a set](../../../../sequences-and-series/convergence/uniform-convergence/normal-convergence-of-series-of-functions/sup-norm-on.md)
- [Real power of a real number](../../../../special-functions/elementary-transcendental-functions/exponentials-logarithms-and-powers/real-powers/rpow.md)

## Proof depends on

- [Modulus of the complex exponential](../../../../special-functions/elementary-transcendental-functions/exponentials-logarithms-and-powers/real-and-complex-exponential-functions/modulus-of-the-complex-exponential.md): the factors $e^{inx}$ have modulus one.
- [Normed vector space](../../../../banach-spaces/normed-spaces/normed-space.md): the triangle inequality for the finite sum.
- [Cauchy–Schwarz inequality in an inner product space](../../../../hilbert-spaces/inner-product-spaces-and-their-completions/cauchy-schwarz.md): the two real vectors on $F$ have entries $|n|^s|a_n|$ and $|n|^{-s}$.

## Sources

- John K. Hunter and Bruno Nachtergaele, [*Applied Analysis*, Chapter 7](https://www.math.ucdavis.edu/~hunter/book/ch7.pdf#page=13), World Scientific, 2001, §7.1, pp. 149–150, (7.1) for the circle and normalization; §7.2, Lemma 7.8, (7.14), p. 159, and the two finite sums in the Cauchy–Schwarz step on p. 160, before the integral comparison.
