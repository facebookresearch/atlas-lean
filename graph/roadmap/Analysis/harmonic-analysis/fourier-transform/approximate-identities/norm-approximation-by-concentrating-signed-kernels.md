# Norm approximation by concentrating signed kernels

Fix $n\ge1$, $1\le p<\infty$ and a real $f\in L^p(\mathbb R^n)$ for Lebesgue measure. Let $(K_i)_{i\ge1}$ be real integrable kernels. Suppose that for some $a\in\mathbb R$,

$$
\int_{\mathbb R^n}K_i(y)\,dy\longrightarrow a,
\qquad \sup_{i\ge1}\int_{\mathbb R^n}|K_i(y)|\,dy<\infty,
$$

and that for every fixed $r>0$,

$$
\lim_{i\to\infty}\int_{\mathbb R^n\setminus B(0,r)}|K_i(y)|\,dy=0.
$$

Writing $(K_i*f)(x)=\int_{\mathbb R^n}K_i(y)f(x-y)\,dy$ almost everywhere, one has

$$
\lim_{i\to\infty}\|K_i*f-af\|_{L^p(\mathbb R^n)}=0.
$$

In particular, for any real $K\in L^1(\mathbb R^n)$ with $a=\int K$ and $K_\varepsilon(y)=\varepsilon^{-n}K(y/\varepsilon)$, one has $\|K_\varepsilon*f-af\|_{L^p(\mathbb R^n)}\to0$ as $\varepsilon\downarrow0$.

## Depends on

- [The space $L^p$ of a measure](../../../../MeasureTheory/lp-spaces/normed-and-ordered-structure-of-lp-spaces/lp-space-of-a-measure/lp.md)
- [Euclidean space $\mathbb{R}^n$](../../../function-spaces/sobolev-embedding-theorem/e.md)
- [Bochner integral](../../../../MeasureTheory/integration/nonnegative-lebesgue-integral/lebesgue-integral/integral.md)
- [Open ball in a pseudometric space](../../../../Topology/metric-spaces/metric-open-ball.md)
- [Mollifier Rescaled](../../../function-spaces/sobolev-spaces-and-variational-foundations/mollifier-rescaled.md)

## Proof depends on

- [Norm of an integral](../../../../MeasureTheory/integration/nonnegative-lebesgue-integral/lebesgue-integral/norm-integral-le-integral-norm.md)
- [Tonelli's theorem for iterated integrals](../../../../MeasureTheory/integration/product-measures-and-iterated-integrals/iterated-integrals/lintegral-lintegral-swap.md)
- [Hölder's inequality for functions with values in $[0, \infty]$](../../../../MeasureTheory/lp-spaces/h-lder-and-minkowski-inequalities-for-integrals/h-lder-s-inequality/lintegral-mul-le-lp-mul-lq.md)
- [Triangle inequality for the $L^p$ seminorm](../../../../MeasureTheory/lp-spaces/triangle-inequality-for-lp-seminorms/e-lp-norm-add-le.md)
- [Almost everywhere strong measurability of the convolution integrand on the product](../../../../MeasureTheory/integration/convolution/aestrongly-measurable-convolution-integrand.md)
- [Haar measure](../../../../MeasureTheory/haar-measure/is-haar-measure.md)
- [Smooth compactly supported functions are dense in $L^p$](../../../../MeasureTheory/lp-spaces/density-of-smooth-functions-in-l/dense-has-compact-support-cont-diff.md)
- [Continuity on a compact uniform space implies uniform continuity](../../../../Topology/uniform-spaces/the-heine-cantor-theorem/continuity-on-a-compact-uniform-space-implies-un.md)
- [Haar integral under scalar dilation](../../../../Combinatorics/elementary-enumeration/analytic-combinatorics/smooth-multiple-and-cone-point-asymptotics/cone-point-asymptotics/haar-integral-under-scalar-dilation.md)
- [Dominated convergence theorem for nonnegative functions](../../../../MeasureTheory/integration/convergence-theorems-and-modes-of-convergence/dominated-convergence-theorem/tendsto-lintegral-of-dominated-convergence.md)

## Sources

- Juha Kinnunen, *Real Analysis*, Aalto University, 2026, [§3.4, Theorem 3.18 and proof, pp. 70–72](https://math.aalto.fi/~jkkinnun/files/real_analysis.pdf#page=73) (dilations), [Remark 3.19, p. 72](https://math.aalto.fi/~jkkinnun/files/real_analysis.pdf#page=75) (signed kernel sequence with convergent mass).
- Kinnunen, [§3.1, Definition 3.1, p. 57](https://math.aalto.fi/~jkkinnun/files/real_analysis.pdf#page=60) and [Theorem 3.4, p. 60](https://math.aalto.fi/~jkkinnun/files/real_analysis.pdf#page=63) (convolution almost everywhere); [§3.2, Definition 3.8, p. 63](https://math.aalto.fi/~jkkinnun/files/real_analysis.pdf#page=66) and [Lemma 3.11(1)–(2), p. 65](https://math.aalto.fi/~jkkinnun/files/real_analysis.pdf#page=68) (dilation, mass and tail); [§1.7, Theorem 1.61, pp. 30–31](https://math.aalto.fi/~jkkinnun/files/real_analysis.pdf#page=33) (translation continuity).

## Related topics

- [Approximate identities in L¹(ℝ)](tendsto-e-lp-norm-convolution-rescale-su.md)
