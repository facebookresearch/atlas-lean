# Steady temperature in a disc with hot and cold semicircles

On the unit circle $e^{i\theta}$, prescribe a temperature $f(\theta)$ of $100\,^\circ\mathrm C$ for $0<\theta<\pi$ and $0\,^\circ\mathrm C$ for $-\pi<\theta<0$. The two junctions have no prescribed temperature. With temperatures expressed in degrees Celsius, use the Fourier convention

$$
\widehat f(j)=\frac1{2\pi}\int_{-\pi}^{\pi} f(t)e^{-ijt}\,dt,\qquad j\in\mathbb Z.
$$

The constant coefficient is $50$. For $j\ne0$ the coefficient is $100(1-(-1)^j)/(2\pi i j)$, so only odd frequencies contribute beyond the constant term. The Poisson integral of these boundary data is a harmonic steady temperature. At $z=re^{i\theta}$ in the open disc it is given by

$$
 u(r,\theta)=50+\frac{200}{\pi}\sum_{k=0}^{\infty}
 \frac{r^{2k+1}\sin((2k+1)\theta)}{2k+1},\qquad 0\le r<1.
$$

In particular, the center has temperature $50\,^\circ\mathrm C$.

## Depends on

- [Open unit disc](../../complex-analysis/geometric-function-theory/riemann-mapping-theorem/unit-disk.md)
- [Poisson Integral](poisson-integral.md)
- [Symmetric Fourier partial sums](../../harmonic-analysis/fourier-series/convergence-of-fourier-series/fourier-partial-sum.md)
- [Oriented interval integral](../../../MeasureTheory/integration/interval-circle-and-periodic-integrals/oriented-interval-integral.md)

## Proof depends on


- [The complex exponential is holomorphic and equal to its own derivative](../../special-functions/elementary-transcendental-functions/exponentials-logarithms-and-powers/real-and-complex-exponential-functions/complex-exponential-derivative.md): integration of each nonconstant exponential reduces the coefficient to its endpoint values on the hot semicircle.
- [The Poisson integral is harmonic](harmonic-on-nhd-poisson-integral.md): the bounded step datum is integrable on the circle, regardless of how its two junction values are filled in, so its Poisson integral is harmonic in the open disc.
- [Bilateral geometric series for the Poisson kernel](../../harmonic-analysis/fourier-series/summability-kernels/poisson-kernel/has-sum-poisson-kernel-circle.md): at $z=e^{i\phi}$ this is the Fourier series of the unit-disc kernel at angular difference $\phi$.

## Expansion

Attach the interior Fourier expansion of the Poisson integral for square-integrable boundary data, with constant term $\widehat g(0)$ and nonzero terms $\widehat g(j)r^{|j|}e^{ij\theta}$ for $0\le r<1$. The kernel series supplies the modes; the remaining step is to integrate that series against the boundary datum using the geometric bound at fixed $r$. This is the passage from equation (2.56) to the Poisson integral in Kinnunen, §2.11, Step 4 and Theorem 2.60, used in Example 2.61. It does not require boundary values at the two junctions.

## Sources

- Juha Kinnunen, *Partial Differential Equations*, Aalto University, 2025, [§2.11, Example 2.61, pp. 45–46](https://math.aalto.fi/~jkkinnun/files/pde.pdf#page=48) (semicircle data, coefficient integral and constant mode); [p. 46](https://math.aalto.fi/~jkkinnun/files/pde.pdf#page=49) (real sine series and center value). See also [§2.11, equation (2.56), p. 42](https://math.aalto.fi/~jkkinnun/files/pde.pdf#page=45) and [Theorem 2.60, p. 45](https://math.aalto.fi/~jkkinnun/files/pde.pdf#page=48) for the interior Fourier representation.
