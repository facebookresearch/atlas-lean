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

## Expansion

Attach the integration over translated periods and interchange of the nonnegative sum with the period integral used in Maheux, §2.1, p. 5, before (2.2).

## Sources

- Patrick Maheux, [*Notes on Heat Kernels on Infinite dimensional Torus*](https://www.idpoisson.fr/maheux/InfiniteTorusV2.pdf#page=4), version 1, February 16, 2008, §2.1: (2.1) and the following display, printed p. 4, give the line kernel and convolution; the periodization and integral decomposition for bounded nonnegative periodic data immediately before (2.2), and (2.2) itself, [p. 5](https://www.idpoisson.fr/maheux/InfiniteTorusV2.pdf#page=5), give the circle normalization and the positive-time heat evolution.
