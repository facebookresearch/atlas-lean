# Unitarity of the periodic Hilbert transform on the zero-mean subspace

Let $H$ be the periodic Hilbert transform on complex $L^2(\mathbb T)$, where $\mathbb T=\mathbb R/(2\pi\mathbb Z)$. On the subspace

$$
Z=\left\{f\in L^2(\mathbb T):\int_0^{2\pi} f(x)\,dx=0\right\},
$$

the restriction of $H$ is unitary: it is a complex-linear bijection from $Z$ onto $Z$ that preserves the inner product. On the full space, $H$ is not unitary: it sends the constant function $1$ to $0$.

## Depends on

- [Fourier multiplier of the periodic Hilbert transform](fourier-multiplier.md)
- [The circle $\mathbb{R}/2\pi\mathbb{Z}$](../fourier-coefficients/convolutions-and-translates-on-the-circle/t.md)
- [The space $L^p$ of a measure](../../../../MeasureTheory/lp-spaces/normed-and-ordered-structure-of-lp-spaces/lp-space-of-a-measure/lp.md)
- [Lebesgue integral](../../../../MeasureTheory/integration/nonnegative-lebesgue-integral/lebesgue-integral/lebesgue-integral.md)
- [Hilbert space](../../../hilbert-spaces/inner-product-spaces-and-their-completions/hilbert-space.md)
- [Linear map](../../../../Algebra/modules/linear-map.md)
- [Bijective function](../../../../SetTheory/sets-functions-relations/functions-composition-and-inverses/bijective-function.md)

## Proof depends on

- [Parseval's identity on the circle](../convergence-of-fourier-series/parseval-identity-on-the-circle.md): zero mean means the zeroth coefficient vanishes. All remaining multipliers have modulus one, so Parseval gives norm preservation, hence inner-product preservation by complex linearity and polarization. On these modes $H^2=-I$, so $-H$ is the inverse on this subspace.

## Sources

- John K. Hunter and Bruno Nachtergaele, *Applied Analysis* (World Scientific, 2001), §8.4, [Example 8.32, p. 200](https://www.math.ucdavis.edu/~hunter/book/ch8.pdf#page=14), final paragraph (the constant mode and unitarity on the zero-mean subspace); [Definition 8.28, p. 199](https://www.math.ucdavis.edu/~hunter/book/ch8.pdf#page=13), for the meaning of unitary.
