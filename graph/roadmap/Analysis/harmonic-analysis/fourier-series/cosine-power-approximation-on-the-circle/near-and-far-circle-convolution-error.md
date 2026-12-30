# Near and far contributions to the circle convolution error

Let $f:\mathbb T\to\mathbb C$ be continuous on $\mathbb T=\mathbb R/(2\pi\mathbb Z)$. Let $(K_n)_{n\in\mathbb N}$ be a positive approximate identity: each $K_n:\mathbb T\to\mathbb R$ is continuous and nonnegative with integral one for length measure over a period, and the mass on $\delta\le |y|\le\pi$ tends to zero for each fixed $\delta>0$. Write the convolution error as

$$
E_n(x)=\int_{-\pi}^{\pi}K_n(y)f(x-y)\,dy-f(x).
$$

For each $\varepsilon>0$ there are $M\in\mathbb R$ and $\delta>0$ such that $|f(u)|\le M$ for every $u\in\mathbb T$ and $|f(u)-f(v)|\le\varepsilon$ whenever $u,v\in\mathbb T$ are less than $\delta$ apart on the circle. With these same constants, for every $n$ and $x\in\mathbb T$,

$$
E_n(x)=\int_{-\pi}^{\pi}K_n(y)\bigl(f(x-y)-f(x)\bigr)\,dy,
$$

$$
|E_n(x)|\le \varepsilon+2M\int_{\delta\le |y|\le\pi}K_n(y)\,dy.
$$

## Depends on

- [Positive approximate identity on the circle](positive-approximate-identity-on-the-circle.md)
- [The circle $\mathbb R/(2\pi\mathbb Z)$](../fourier-coefficients/convolutions-and-translates-on-the-circle/t.md)
- [Continuous map between topological spaces](../../../../Topology/topological-spaces/continuous-map.md)
- [Lebesgue measure on the real line](../../../../MeasureTheory/lebesgue-measure/lebesgue-measure-on-euclidean-spaces/lebesgue-measure-on-the-real-line/lebesgue-measure.md)
- [Oriented interval integral](../../../../MeasureTheory/integration/interval-circle-and-periodic-integrals/oriented-interval-integral.md)
- [Bochner integral](../../../../MeasureTheory/integration/nonnegative-lebesgue-integral/lebesgue-integral/integral.md)

## Proof depends on

- [Compactness of the additive circle](compactness-of-the-additive-circle.md)
- [Extreme value theorem](../../../../Topology/compactness/extreme-value-theorem/exists-is-max-on.md): $|f|$ is bounded on the compact circle.
- [Heine–Cantor theorem](../../../../Topology/uniform-spaces/the-heine-cantor-theorem/continuity-on-a-compact-uniform-space-implies-un.md): one radius $\delta$ works for every $x$.
- [Homogeneity of the integral](../../../../MeasureTheory/integration/nonnegative-lebesgue-integral/additivity-of-the-integral/integral-smul.md) and [additivity of the integral](../../../../MeasureTheory/integration/nonnegative-lebesgue-integral/additivity-of-the-integral/integral-add.md): the unit mass of $K_n$ gives the error identity.
- [Norm of an integral](../../../../MeasureTheory/integration/nonnegative-lebesgue-integral/lebesgue-integral/norm-integral-le-integral-norm.md): the absolute error is at most the integral of $K_n(y)|f(x-y)-f(x)|$.
- [Monotonicity of the integral](../../../../MeasureTheory/integration/nonnegative-lebesgue-integral/lebesgue-integral/integral-mono.md): for $|y|<\delta$ the difference in absolute value is at most $\varepsilon$; on the rest of the period it is at most $2M$.

## Sources

- Juha Kinnunen, *Partial Differential Equations*, Aalto University (2025), [§2.1, Remark 2.3, p. 7](https://math.aalto.fi/~jkkinnun/files/pde.pdf#page=10), [§2.9, p. 32](https://math.aalto.fi/~jkkinnun/files/pde.pdf#page=35), and [§2.14, Definition 2.72, Remark 2.73(1) and proof of Theorem 2.74, pp. 61–63](https://math.aalto.fi/~jkkinnun/files/pde.pdf#page=64): the nonnegative case, error identity on p. 62 and two-region estimate with a common radius on p. 63. In the notation here, $K_n$ is the density with respect to length (Kinnunen’s kernel divided by $2\pi$), $\varepsilon$ corresponds to $\eta$, and $M$ denotes the supremum of $|f|$.
- The mathlib Community, *mathlib4*, revision `fc4f59e577feb1a4956671bc04ac18aaaf8cd842`, [`integral_Icc_eq_integral_Ioc` and `integral_Icc_eq_integral_Ico`](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/MeasureTheory/Integral/Bochner/Set.lean#L697-L703) for the inclusion of the endpoints $\pm\delta$ omitted in Kinnunen’s tail integral.
- John K. Hunter and Bruno Nachtergaele, *Applied Analysis*, World Scientific (2001), authors’ PDF edition updated July 21, 2005, §7.1, pp. 149–150 (periodic representatives, integration and convolution (7.2)) (not read; unverified); Definition 7.1 and proof of Theorem 7.2, pp. 151–152, (7.3)–(7.6) and the estimate split at $\delta$ (not read; unverified).
