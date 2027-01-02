# Uniform convergence of convolutions with a positive approximate identity

On $\mathbb T=\mathbb R/(2\pi\mathbb Z)$, let $f:\mathbb T\to\mathbb C$ be continuous. Suppose $(K_n)_{n\in\mathbb N}$ is a positive approximate identity: each $K_n:\mathbb T\to\mathbb R$ is continuous and nonnegative with integral one for length measure $dy$ over a period, and for each $\delta>0$,

$$
\lim_{n\to\infty}\int_{\delta\le |y|\le\pi}K_n(y)\,dy=0.
$$

Then the convolution errors $E_n$ tend to zero uniformly:

$$
\lim_{n\to\infty}\sup_{x\in\mathbb T}|E_n(x)|=0,
\qquad E_n(x)=\int_{-\pi}^{\pi}K_n(y)f(x-y)\,dy-f(x).
$$

## Depends on

- [Positive approximate identity on the circle](positive-approximate-identity-on-the-circle.md)
- [The circle $\mathbb R/(2\pi\mathbb Z)$](../fourier-coefficients/convolutions-and-translates-on-the-circle/t.md)
- [Continuous map between topological spaces](../../../../Topology/topological-spaces/continuous-map.md)
- [Lebesgue measure on the real line](../../../../MeasureTheory/lebesgue-measure/lebesgue-measure-on-euclidean-spaces/lebesgue-measure-on-the-real-line/lebesgue-measure.md)
- [Bochner integral](../../../../MeasureTheory/integration/nonnegative-lebesgue-integral/lebesgue-integral/integral.md)
- [Oriented interval integral](../../../../MeasureTheory/integration/interval-circle-and-periodic-integrals/oriented-interval-integral.md)
- [Supremum norm of a continuous map on a compact space](../../../banach-spaces/normed-spaces/two-norms-on-continuous-functions/uniform-cauchy-limits-in-the-maximum-norm/supremum-norm.md)
- [Circle convolution error](near-and-far-circle-convolution-error.md): the notation $E_n$.

## Proof depends on

- [Near and far contributions to the circle convolution error](near-and-far-circle-convolution-error.md): taking the supremum over $x$ and then the limit superior in $n$, the concentration condition above gives $\limsup_{n\to\infty}\sup_{x\in\mathbb T}|E_n(x)|\le\varepsilon$ for every $\varepsilon>0$.

## Sources

- Juha Kinnunen, *Partial Differential Equations*, Aalto University (2025), [§2.1, Remark 2.3, p. 7](https://math.aalto.fi/~jkkinnun/files/pde.pdf#page=10), [§2.9, p. 32](https://math.aalto.fi/~jkkinnun/files/pde.pdf#page=35), and [§2.14, Definition 2.72, Remark 2.73(1) and Theorem 2.74 with proof, pp. 61–63](https://math.aalto.fi/~jkkinnun/files/pde.pdf#page=64): uniform convergence for continuous periodic data. The nonnegative kernels here are indexed by $n\to\infty$ rather than a scale tending to zero; $K_n$ denotes the density for length measure, i.e. Kinnunen’s kernel divided by $2\pi$. The display on p. 63 bounds the far contribution by a constant times the tail mass, which tends to zero at each fixed radius.
- The mathlib Community, *mathlib4*, revision `fc4f59e577feb1a4956671bc04ac18aaaf8cd842`, [`integral_Icc_eq_integral_Ioc` and `integral_Icc_eq_integral_Ico`](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/MeasureTheory/Integral/Bochner/Set.lean#L697-L703) for the tail endpoints, and [`Filter.limsup_le_limsup`](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/Order/LiminfLimsup.lean#L171-L176) and [`Filter.Tendsto.limsup_eq`](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/Topology/Order/LiminfLimsup.lean#L189-L192) for the limit superior comparison.
- John K. Hunter and Bruno Nachtergaele, *Applied Analysis*, World Scientific (2001), authors’ PDF edition updated July 21, 2005, §7.1, pp. 149–150 (circle, integration and convolution (7.2)) (not read; unverified); Definition 7.1 and Theorem 7.2 with proof, pp. 151–152, especially (7.5)–(7.6) and the limit superior on p. 152 (not read; unverified).

## Related topics

- [Fejér's theorem: uniform convergence of Cesàro–Fourier means](../summability-kernels/fej-r-kernel-and-fej-r-s-theorem/fejer-uniform-convergence.md)
