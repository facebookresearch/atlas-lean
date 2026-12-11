# Whole-line Gaussian representation of periodic heat flow

Let $f$ be a bounded, measurable, nonnegative $2\pi$-periodic function on $\mathbb R$. At time $t>0$ write the line heat kernel for diffusivity one as

$$
p_t(y)=(4\pi t)^{-1/2}\exp\!\left(-\frac{y^2}{4t}\right).
$$

For $x\in[-\pi,\pi]$, the periodic heat evolution of $f$ is given by either integral:

$$
\int_{\mathbb R}p_t(x-y)f(y)\,dy
=\int_{-\pi}^{\pi}\left(2\pi\sum_{k\in\mathbb Z}p_t(x-z+2\pi k)\right)f(z)\,\frac{dz}{2\pi}.
$$

The expression in parentheses is the circle heat kernel at $x-z$, normalized for integration against $dz/(2\pi)$.

## Depends on

- [Heat kernel on the circle](heat-kernel-on-the-circle.md)
- [Gaussian solution of the diffusion equation on the line](../../../partial-differential-equations/heat-equation/fick-diffusion/gauss.md)
- [Pointwise bounded measurable complex function](../../../../MeasureTheory/measurable-spaces/pointwise-bounded-measurable-functions-and-unifo/bounded-measurable-function.md): here the values are nonnegative real numbers.
- [Bochner integral](../../../../MeasureTheory/integration/nonnegative-lebesgue-integral/lebesgue-integral/integral.md)
- [Oriented interval integral](../../../../MeasureTheory/integration/oriented-interval-integral.md)

## Proof depends on

- [Integrals over a subgroup fundamental domain as sums over cosets](../../../../MeasureTheory/haar-measure/fundamental-domains/fundamental-domains-of-subgroups/set-lintegral-i-union-inv-smul-eq-and-se.md): use the translation group $2\pi\mathbb Z$, its trivial subgroup, and $[-\pi,\pi)$ as fundamental domain. For fixed $x$, unfold the nonnegative integrand $p_t(x-y)f(y)$; the translates of $f$ agree and changing the sign of the integer index does not change the sum. Endpoints have Lebesgue measure zero. Converting $dz$ to Haar probability $dz/(2\pi)$ accounts for the prefactor $2\pi$.

## Sources

- Patrick Maheux, [*Notes on Heat Kernels on Infinite dimensional Torus*](https://www.idpoisson.fr/maheux/InfiniteTorusV2.pdf#page=4), version 1, February 16, 2008, §2.1: (2.1) and the following display, printed p. 4, give the line kernel and convolution; the periodization and integral decomposition for bounded nonnegative periodic data immediately before (2.2), and (2.2) itself, [p. 5](https://www.idpoisson.fr/maheux/InfiniteTorusV2.pdf#page=5), give the circle normalization and the positive-time heat evolution. Maheux also gives the integer Fourier coefficients $e^{-tn^2}$ of this periodization at the end of p. 5.
