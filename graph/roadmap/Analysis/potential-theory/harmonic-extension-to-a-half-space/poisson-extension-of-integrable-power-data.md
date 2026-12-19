# Harmonic Poisson extension with an $L^p$ boundary trace

Let $n\ge1$, $1\le p<\infty$, and let $f\in L^p(\mathbb R^n)$ be real, with Lebesgue measure. For $y>0$ form the horizontal convolution

$$
 u(x,y)=\int_{\mathbb R^n}P_y(x-z)f(z)\,dz,\qquad
 P_y(z)=\frac{\Gamma((n+1)/2)}{\pi^{(n+1)/2}}\frac{y}{(|z|^2+y^2)^{(n+1)/2}}.
$$

The function $u$ is harmonic in $(x,y)\in\mathbb R^n\times(0,\infty)$. Each slice satisfies $\|u(\cdot,y)\|_p\le\|f\|_p$. As $y\downarrow0$, its boundary values are recovered in both senses:

$$
 \lim_{y\downarrow0} u(x,y)=f(x)\quad\text{for Lebesgue-almost every }x,
 \qquad
 \lim_{y\downarrow0}\|u(\cdot,y)-f\|_p=0.
$$

The pointwise limit is along the vertical line above $x$; continuity of the boundary data is not assumed.

## Depends on

- [The space $L^p$ of a measure](../../../MeasureTheory/lp-spaces/normed-and-ordered-structure-of-lp-spaces/lp-space-of-a-measure/lp.md)
- [Almost everywhere](../../../MeasureTheory/measures/measures-and-countable-additivity/measures/ae.md)
- [Is Harmonic On](../uniqueness-and-growth-of-harmonic-functions/amr22-problem3027/is-harmonic-on.md)
- [Euclidean Volume](../../../Geometry/convex-geometry/convex-bodies/symmetric-mahler-volume-bound/euclidean-volume.md)
- [Recurrence of the gamma function](../../special-functions/gamma-function/gamma-function-recurrence.md): the normalization uses Euler’s integral $\Gamma(s)=\int_0^\infty t^{s-1}e^{-t}\,dt$ at $s=(n+1)/2>0$.
- [Bochner integral](../../../MeasureTheory/integration/nonnegative-lebesgue-integral/lebesgue-integral/integral.md)

## Proof depends on

- [Fourier transform of a horizontal Poisson kernel slice](fourier-transform-of-a-poisson-kernel-slice.md): the zero-frequency identity gives unit mass for the nonnegative kernel. Together with the dilation formula, this normalizes both boundary limits.

## Expansion

Attach the convolution contraction, interior harmonicity, and the radial decreasing and finite-exponent approximation results invoked in Kinnunen, *Real Analysis*, §3.8, pp. 84–85.

## Sources

- Juha Kinnunen, *Real Analysis*, Aalto University, 2026, [§3.8, kernel, dilation and norm bound, p. 84](https://math.aalto.fi/~jkkinnun/files/real_analysis.pdf#page=87), [harmonic equation and both boundary limits, p. 85, before Remark 3.31](https://math.aalto.fi/~jkkinnun/files/real_analysis.pdf#page=88); [Theorem 3.4, p. 60](https://math.aalto.fi/~jkkinnun/files/real_analysis.pdf#page=63), [Theorem 3.14, p. 67](https://math.aalto.fi/~jkkinnun/files/real_analysis.pdf#page=70), and [Theorem 3.18, pp. 70–72](https://math.aalto.fi/~jkkinnun/files/real_analysis.pdf#page=73).

## Related topics

- [Poisson extension of bounded continuous data on a half-space](../green-s-identities-and-green-s-functions/poisson-extension-on-a-half-space.md)
