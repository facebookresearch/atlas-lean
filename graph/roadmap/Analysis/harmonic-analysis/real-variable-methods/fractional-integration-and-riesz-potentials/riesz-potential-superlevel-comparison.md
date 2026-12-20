# Superlevel measure comparison for Riesz potentials

Let $n$ be a positive integer, let $0<\alpha<n$, and put $q=n/(n-\alpha)$. Let $f$ be a nonnegative Lebesgue-measurable function on $\mathbb R^n$ with $0<\|f\|_{L^1(\mathbb R^n)}<\infty$. Interpret the unnormalized Riesz potential $I_\alpha f$ as a nonnegative integral, allowing the value $+\infty$ and ignoring the kernel at the single point where it is singular. Write $Mf$ for the centered Hardy–Littlewood maximal function and $|E|$ for the Lebesgue measure of a set $E$. There is a constant $c>0$ depending only on $n$ and $\alpha$ such that for every $t>0$,

$$
\left|\{x\in\mathbb R^n:I_\alpha f(x)>t\}\right|
\le
\left|\{x\in\mathbb R^n:Mf(x)>c\,t^q\|f\|_{L^1(\mathbb R^n)}^{1-q}\}\right|.
$$

## Depends on

- [Euclidean Riesz potential](euclidean-riesz-potential.md)
- [Centered maximal function on Euclidean space](../sobolev-regularity-of-maximal-functions/centered-maximal-function-on-euclidean-space.md)
- [The space $L^p$ of a measure](../../../../MeasureTheory/lp-spaces/normed-and-ordered-structure-of-lp-spaces/lp-space-of-a-measure/lp.md)
- [Euclidean Volume](../../../../Geometry/convex-geometry/convex-bodies/symmetric-mahler-volume-bound/euclidean-volume.md)

## Proof depends on

- [Pointwise interpolation for Riesz potentials](pointwise-interpolation-for-riesz-potentials.md)
- [Monotonicity of a measure](../../../../MeasureTheory/measures/measures-and-countable-additivity/measures/measure-mono.md)

## Sources

- Juha Kinnunen, Sobolev Spaces, Department of Mathematics, Aalto University, 2026 version, §5.2, Remark 5.19 and equation (5.18), printed p. 130, https://math.aalto.fi/~jkkinnun/files/sobolev_spaces.pdf#page=133.
