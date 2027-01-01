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
- [Young’s convolution bound for an integrable kernel](young-lp-l1-convolution-bound.md)
- [Mass and tails of dilated integrable kernels](../../../MeasureTheory/integration/convolution/convolutions-with-radial-decreasing-kernels/mass-and-concentration-of-dilated-integrable-kernels.md)
- [Maximal bound for radially nonincreasing convolution kernels](../../../MeasureTheory/integration/convolution/convolutions-with-radial-decreasing-kernels/maximal-bound-for-radial-decreasing-convolutions.md)

## Expansion

For the almost-everywhere vertical limit, attach the finite-exponent case of Kinnunen’s Theorem 3.14 (§3.3, pp. 67–69). The linked radial maximal bound and dilation lemma support that proof; it also uses the weak $L^1$ and strong $L^p$ Hardy–Littlewood maximal estimates (Theorems 2.17 and 2.22) and density of compactly supported continuous functions in $L^p$ (Theorem 1.57). For the norm limit, attach the integrable-kernel approximation theorem for $1\le p<\infty$ (Theorem 3.18, §3.4, pp. 70–72), whose proof uses the dilation lemma and continuity of translations in $L^p$ (Theorem 1.61). For interior harmonicity, verify that the Poisson kernel has zero Laplacian in the open half-space and justify passing the second horizontal and height derivatives under the convolution integral for $L^p$ data. Section 3.8, p. 85, states the Laplace equation without proving it.

## Sources

- Juha Kinnunen, *Real Analysis*, Aalto University, 2026, [§3.8, kernel, dilation and norm bound, p. 84](https://math.aalto.fi/~jkkinnun/files/real_analysis.pdf#page=87), [harmonic equation and both boundary limits, p. 85, before Remark 3.31](https://math.aalto.fi/~jkkinnun/files/real_analysis.pdf#page=88); [Theorem 3.4, p. 60](https://math.aalto.fi/~jkkinnun/files/real_analysis.pdf#page=63), [Theorem 3.14, p. 67](https://math.aalto.fi/~jkkinnun/files/real_analysis.pdf#page=70), and [Theorem 3.18, pp. 70–72](https://math.aalto.fi/~jkkinnun/files/real_analysis.pdf#page=73).

## Related topics

- [Poisson extension of bounded continuous data on a half-space](../green-s-identities-and-green-s-functions/poisson-extension-on-a-half-space.md)
