# Fourier series of periodic heat convolution

Let $g$ be real-valued, $2\pi$-periodic and integrable over $[-\pi,\pi]$. For each $j\in\mathbb Z$, write its Fourier coefficient as

$$
\widehat g(j)=\frac{1}{2\pi}\int_{-\pi}^{\pi}g(s)e^{-ijs}\,ds.
$$

Let $H_t$ be the heat kernel of the unit circle for diffusivity one. At each $t>0$ and $-\pi\leq\theta<\pi$, its convolution with $g$ has the absolutely convergent series

$$
\frac{1}{2\pi}\int_{-\pi}^{\pi}g(s)H_t(\theta-s)\,ds
=\sum_{j\in\mathbb Z}\widehat g(j)e^{-tj^2}e^{ij\theta}.
$$

## Depends on

- [Heat kernel on the circle](heat-kernel-on-the-circle.md)
- [Partial Fourier sums](../../summability-kernels/fej-r-kernel-and-fej-r-s-theorem/partial-fourier-sum.md): the coefficients and the convention for symmetric partial sums.
- [The space $L^p$ of a measure](../../../../../MeasureTheory/lp-spaces/normed-and-ordered-structure-of-lp-spaces/lp-space-of-a-measure/lp.md)
- [Oriented interval integral](../../../../../MeasureTheory/integration/interval-circle-and-periodic-integrals/oriented-interval-integral.md)

## Proof depends on

- [Fourier characters at a difference](../../summability-kernels/fej-r-kernel-and-fej-r-s-theorem/fourier-sub-eq.md)
- [Summable exp neg mul sq](../../../../../NumberTheory/modular-forms-q-series/modular-forms/epstein-zeta-kronecker-limit-formulas-eta-function/epstein-zeta-function-of-a-binary-form/summable-exp-neg-mul-sq.md)
- [Dominated convergence theorem along a countably generated filter](../../../../../MeasureTheory/integration/convergence-theorems-and-modes-of-convergence/dominated-convergence-theorem/dominated-convergence-theorem-along-a-countably-generated-filter.md)
- [A Fourier coefficient is bounded by the L¹ norm](../riemann-lebesgue-lemma/norm-fourier-coeff-le-integral-norm.md): use Haar probability on the circle, so the bound is $(2\pi)^{-1}\int_{-\pi}^{\pi}|g(s)|\,ds$, uniformly in the index.

## Sources

- Juha Kinnunen, [*Partial Differential Equations*](https://math.aalto.fi/~jkkinnun/files/pde.pdf#page=53), Aalto University, 2025. [Definition 2.18, printed p. 15](https://math.aalto.fi/~jkkinnun/files/pde.pdf#page=18), fixes the coefficient and summation conventions. In §2.12, pp. 47–48 give the real periodic data and (2.63); pp. 50–51, Steps 3–4 and Theorem 2.64, give the absolutely convergent positive-time series for integrable data and its normalized convolution form.
