# Fourier transform of a horizontal Poisson kernel slice

On the boundary $\mathbb R^n$ of the upper half-space, $n\ge1$, let $P_y$ be the Poisson kernel at height $y>0$:

$$
 P_y(x)=\frac{\Gamma((n+1)/2)}{\pi^{(n+1)/2}}\,
 \frac{y}{(|x|^2+y^2)^{(n+1)/2}},\qquad x\in\mathbb R^n.
$$

The Fourier transform in the horizontal variables, using the negative angular phase and Lebesgue measure, is

$$
 \int_{\mathbb R^n}P_y(x)e^{-i x\cdot\xi}\,dx=e^{-y|\xi|},\qquad \xi\in\mathbb R^n.
$$

In particular, the integral of each slice is one, its value at zero frequency.

## Depends on

- [Fourier integral at an inverse continuous character](../../harmonic-analysis/continuous-character-fourier-integrals/fourier-integral.md)
- [Euclidean Volume](../../../Geometry/convex-geometry/convex-bodies/symmetric-mahler-volume-bound/euclidean-volume.md)
- [Euler gamma function](../../special-functions/gamma-function/euler-gamma-function/README.md)
- [Bochner integral](../../../MeasureTheory/integration/nonnegative-lebesgue-integral/lebesgue-integral/integral.md)

## Proof depends on

- [Fourier transform of a Gaussian on a real inner product space](../../harmonic-analysis/time-frequency-representations/gaussian-fourier-transform.md): evaluate the inverse integral of each Gaussian in the representation of the exponential radial multiplier, with frequency measured in radians.
- [Fourier inversion formula](../../harmonic-analysis/fourier-transform/fourier-inv-fourier-eq.md): recover the kernel from the integrable multiplier, using the matching inverse normalization.
- [Tonelli's theorem for iterated integrals](../../../MeasureTheory/integration/iterated-integrals/lintegral-lintegral-swap.md): the integrated absolute Gaussian weight is finite, justifying the interchange in the Fourier calculation.

## Expansion

Attach the scalar integral from Lemma 3.27 and the resulting Gamma-integral evaluation in Kinnunen, §3.9, pp. 86–88.

## Sources

- Juha Kinnunen, *Partial Differential Equations*, Aalto University, 2025, [§3.9, Lemmas 3.26–3.27 and the stated Fourier convention for the kernel, p. 86](https://math.aalto.fi/~jkkinnun/files/pde.pdf#page=89), [Gaussian calculation, p. 87](https://math.aalto.fi/~jkkinnun/files/pde.pdf#page=90), and [rescaling to all positive heights and unit integral, p. 88](https://math.aalto.fi/~jkkinnun/files/pde.pdf#page=91).

## Related topics

- [Green's function and Poisson kernel of a half-space](../green-s-identities-and-green-s-functions/green-and-poisson-kernels-of-a-half-space.md)
