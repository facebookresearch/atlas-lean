# Near-optimal multilinear Kakeya inequality

Let $d\geq2$, let $0<\delta\leq1$, and let $\mathbb T_1,\ldots,\mathbb T_d$ be finite [transversal](multilinear-kakeya-scale-loss.md) families of [$\delta$-tubes](multilinear-kakeya-scale-loss.md).

For each $d/(d-1)<q\leq\infty$, there exists $C>0$, independent of $\delta$ and the families, such that

$$
\left\|\prod_{j=1}^d\left(\sum_{T\in\mathbb T_j}\chi_T\right)\right\|_{L^{q/d}(\mathbb R^d)}
\leq C\prod_{j=1}^d\left(\delta^{d/q}\#\mathbb T_j\right),
$$

Furthermore, for each $\varepsilon>0$, there exists $C>0$, similarly independent of $\delta$ and the families, such that

$$
\left\|\prod_{j=1}^d\left(\sum_{T\in\mathbb T_j}\chi_T\right)\right\|_{L^{1/(d-1)}(B(0,1))}
\leq C\delta^{-\varepsilon}
\prod_{j=1}^d\left(\delta^{d-1}\#\mathbb T_j\right).
$$

Here $B(0,1)$ is the Euclidean unit ball and both norms are [$L^p$ norms](../../../MeasureTheory/lp-spaces/normed-and-ordered-structure-of-lp-spaces/lp-space-of-a-measure/lp.md) for Lebesgue measure. At $q=\infty$, $q/d=\infty$ and $d/q=0$. The statements include empty tube families, with empty sums equal to zero.

## Depends on

- [Multilinear Kakeya estimates with scale loss](multilinear-kakeya-scale-loss.md)
- [Real $n$-space with the Euclidean norm](../../function-spaces/radial-sobolev-embedding/rn.md)
- [Open ball in a pseudometric space](../../../Topology/metric-spaces/metric-open-ball.md)
- [Euclidean Volume](../../../Geometry/convex-geometry/convex-bodies/symmetric-mahler-volume-bound/euclidean-volume.md)
- [Indicator function of a set](../../../Algebra/algebraic-identities/indicator-one.md)
- [The space $L^p$ of a measure](../../../MeasureTheory/lp-spaces/normed-and-ordered-structure-of-lp-spaces/lp-space-of-a-measure/lp.md)

## Proof depends on

- [Approximate monotonicity of perturbed Gaussian mixtures](perturbed-gaussian-approximate-monotonicity.md)
- [Determinant bound for perturbed Gaussian mixtures](perturbed-gaussian-determinant-bound.md)
- [Volumetric covering bound for Euclidean balls](../../banach-spaces/geometry-of-banach-spaces/metric-and-nonlinear-geometry/euclidean-ball-net.md)
- [Lebesgue measure under an invertible affine map](../../../Probability/distributions/continuous/gaussian-and-log-normal-laws/multivariate-normal-distribution/gaussian-density/map-affine-equiv-volume.md)
- [Monotonicity of the integral](../../../MeasureTheory/integration/nonnegative-lebesgue-integral/lebesgue-integral/lintegral-mono.md)
- [Additivity of the integral when one function is measurable](../../../MeasureTheory/integration/nonnegative-lebesgue-integral/additivity-of-the-integral/lintegral-add-left.md)
- [Hölder's inequality, geometric-mean form](../../../InformationTheory/channel-coding/random-coding-bound-and-gallager-s-exponent/sum-rpow-mul-rpow-le.md)

## Sources

- J. Bennett, A. Carbery and T. Tao, *On the multilinear restriction and Kakeya conjectures*, Acta Math. **196** (2006), 261–302, Theorem 1.15; Section 4, opening description of the perturbed Loomis–Whitney route; Section 2, paragraph identifying Theorem 1.15 with $K^*$ estimates. [DOI: 10.1007/s11511-006-0006-4](https://doi.org/10.1007/s11511-006-0006-4).
