# A sum of absolute sines against the Fourier coefficients of a function

Let $K$ be a continuous real $2\pi$-periodic function whose Fourier coefficients $\widehat K(k)=(2\pi)^{-1}\int_0^{2\pi}K(t)e^{-ikt}\,dt$ are real and satisfy $\sum_{k\in\mathbb Z}|\widehat K(k)|<\infty$. Then for every real $\delta$

$$
\sum_{k\ge1}\widehat K(k)\,|\sin(k\delta)|=\frac{K(0)}\pi-\frac2\pi\sum_{m\ge1}\frac{K(2m\delta)}{4m^2-1}.
$$

So if $K\ge0$, the sum on the left is at most $K(0)/\pi$, with equality if and only if $K(2m\delta)=0$ for every $m\ge1$.

The formula itself uses no sign of $K$ or of its coefficients. The mean value $\widehat K(0)$ does not appear in it.

## Depends on

- [Fourier coefficient on the additive circle](../fourier-basis-of-the-circle/coefficient.md)

## Proof depends on

- [The Fourier series of the absolute value of the sine](series-of-the-absolute-sine.md)
- [Uniform convergence from summable Fourier coefficients](../convergence-of-fourier-series/uniform-sum-from-summable-fourier-coefficients.md), for $K(x)=\widehat K(0)+2\sum_{k\ge1}\widehat K(k)\cos(kx)$
- Fubini's theorem for absolutely summable double series: a double series whose absolute values have a finite sum can be summed in either order (Mathlib, `Summable.tsum_comm`); here the double series of $\widehat K(k)\cos(2mk\delta)/(4m^2-1)$ has absolute values at most $|\widehat K(k)|/(4m^2-1)$, whose sum is the product of $\sum_k|\widehat K(k)|$ and $\sum_m1/(4m^2-1)=1/2$

## Expansion

The statement and its proof are derived here; no further steps need pages.

## Sources

- K. Soundararajan, *Equidistribution of Zeros of Polynomials*, American Mathematical Monthly 126 (2019), no. 3, <https://doi.org/10.1080/00029890.2019.1546078>, in the numbering of arXiv:1802.06506v1: §4, Lemma 6 and its proof, pp. 8–10 (not read; unverified), as background for the use of the series of $|\sin x|$.

The statement in this form and its proof are derived here.
