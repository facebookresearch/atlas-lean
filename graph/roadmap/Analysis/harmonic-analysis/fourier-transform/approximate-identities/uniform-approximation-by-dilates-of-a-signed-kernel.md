# Uniform approximation by dilates of a signed kernel

Let $n\ge1$, let $K\in L^1(\mathbb R^n)$ be real, and write $a=\int_{\mathbb R^n}K(y)\,dy$. Take a bounded uniformly continuous real function $f$ on $\mathbb R^n$. For $\varepsilon>0$ put $K_\varepsilon(y)=\varepsilon^{-n}K(y/\varepsilon)$. Then

$$
\lim_{\varepsilon\downarrow0}\sup_{x\in\mathbb R^n}
\left|\int_{\mathbb R^n}K_\varepsilon(y)f(x-y)\,dy-a f(x)\right|=0.
$$

The supremum is over all spatial points for this uniformly continuous representative, not just a pointwise almost-everywhere limit.

## Depends on

- [Euclidean space $\mathbb{R}^n$](../../../function-spaces/sobolev-embedding-theorem/e.md)
- [The space $L^p$ of a measure](../../../../MeasureTheory/lp-spaces/normed-and-ordered-structure-of-lp-spaces/lp-space-of-a-measure/lp.md)
- [Mollifier Rescaled](../../../function-spaces/sobolev-spaces-and-variational-foundations/mollifier-rescaled.md)
- [Uniform continuity of a function on a subset](../../../../Topology/uniform-spaces/uniform-continuity-real.md)
- [Bochner integral](../../../../MeasureTheory/integration/nonnegative-lebesgue-integral/lebesgue-integral/integral.md)

## Proof depends on

- [Norm of an integral](../../../../MeasureTheory/integration/nonnegative-lebesgue-integral/lebesgue-integral/norm-integral-le-integral-norm.md)
- [Haar integral under scalar dilation](../../../../Combinatorics/elementary-enumeration/analytic-combinatorics/smooth-multiple-and-cone-point-asymptotics/cone-point-asymptotics/haar-integral-under-scalar-dilation.md): $\int_{\mathbb R^n}K_\varepsilon(y)f(x-y)\,dy=\int_{\mathbb R^n}K(z)f(x-\varepsilon z)\,dz$ for Lebesgue measure.
- [Monotone convergence theorem](../../../../MeasureTheory/integration/monotone-convergence-theorem/monotone-convergence-integrals.md): $\int_{|z|>R}|K(z)|\,dz\to0$ as $R\to\infty$.

## Sources

- Juha Kinnunen, *Real Analysis*, Aalto University, 2026, [§3.4, warning immediately following Theorem 3.18, p. 70](https://math.aalto.fi/~jkkinnun/files/real_analysis.pdf#page=73) (uniform convergence for uniformly continuous data in the essentially bounded class).
- Kinnunen, [§3.2, Definition 3.8, p. 63](https://math.aalto.fi/~jkkinnun/files/real_analysis.pdf#page=66) and [Lemma 3.11(1)–(2), p. 65](https://math.aalto.fi/~jkkinnun/files/real_analysis.pdf#page=68) (dilation, signed mass and absolute tail).

## Related topics

- [Convolution of an integrable and a bounded function is uniformly continuous](../../../../MeasureTheory/integration/convolution/uniform-continuity-of-convolutions/uniform-continuous-convolution-integrabl.md)
