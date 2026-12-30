# Divergence theorem for fields continuously differentiable up to the boundary

Hunter states the following divergence theorem (§1.12, Theorem 1.46, p. 17) (not read; unverified).

Let $n\ge 1$ be an integer and $U\subseteq\mathbb R^n$ a bounded open set with $C^1$ boundary. Let $F=(F_1,\ldots,F_n):\overline U\to\mathbb R^n$ have each component in $C^1(\overline U)$: the components are continuous on $\overline U$ and their first partial derivatives in $U$ extend continuously to $\overline U$. Write $\operatorname{div}F=\sum_{i=1}^n\partial_iF_i$ in $U$.

Here $dx$ denotes Lebesgue measure and $dS$ denotes normalized $(n-1)$-dimensional Hausdorff measure on $\partial U$. The unit normal $\nu$ points out of $U$. In dimension one these conventions mean counting measure and normals $-1$ at left endpoints and $+1$ at right endpoints. Then

$$
\int_U \operatorname{div}F\,dx=\int_{\partial U}F\cdot\nu\,dS.
$$

## Depends on

- [Domain with $C^k$ boundary](../../../Biology/cancer-genomics/branching-and-phenotype-structured-tumour-models/phenotype-structured-models-of-tumour-evolution/part-02/has-boundary-of-class.md)
- [Continuous derivatives up to the boundary](differentiability-up-to-the-boundary.md)
- [Divergence of a vector field](../../../Probability/stochastic-calculus/fokker-planck-equation/divergence.md)
- [Outward unit normal](../../../Biology/population-dynamics/lotka-volterra-predator-prey-model/spatial-and-game-population-dynamics/inverse-problems-for-coupled-reaction-diffusion-systems/is-outward-unit-normal.md)
- [Surface measure on the boundary](../../../Biology/biophysics/weak-cahn-hilliard-darcy-tumour-models/surface-measure.md)
- [Bochner integral](../../../MeasureTheory/integration/nonnegative-lebesgue-integral/lebesgue-integral/integral.md)

## Proof depends on

- [Heine–Borel theorem](../../../Topology/metric-spaces/heine-borel.md)
- [Smooth partitions of unity subordinate to a finite open cover](../../distributions/test-function-partition-of-unity.md)
- [Product rule for partial derivatives](../../../Probability/stochastic-calculus/fokker-planck-equation/pderiv-mul.md)
- [Fréchet derivative of a composition](../../calculus-in-normed-spaces/frechet-derivatives/fr-chet-differentiability/composition.md)
- [Change of variables on an injective differentiable image](../../real-functions/multivariable-calculus/integration-in-several-variables/change-of-variables-on-an-injective-differentiable-image.md)
- [Product integral as an iterated integral](../../../MeasureTheory/integration/product-measures-and-iterated-integrals/iterated-integrals/product-integral-as-an-iterated-integral.md)
- [Integral of a derivative on an ordered interval](../../real-functions/integration/integral-of-a-derivative-on-an-ordered-interval.md)
- [Hausdorff measure on an embedded $C^1$ submanifold](../../../MeasureTheory/geometric-measure-theory/euclidean-hausdorff-measure/hausdorff-measure-on-an-embedded-c1-submanifold.md) — for $n\ge 2$.
- [Additivity of the integral of integrable functions](../../../MeasureTheory/integration/nonnegative-lebesgue-integral/additivity-of-the-integral/integral-add.md)

## Expansion

- Endpoint flux on a finite union of intervals.
- Local flux formula on a $C^1$ boundary graph in dimensions $n\ge 2$.
- Finiteness of surface measure on a compact $C^1$ boundary.

## Related topics

- [Mathlib's divergence theorem for a closed coordinate box](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/MeasureTheory/Integral/DivergenceTheorem.lean#L267-L274)
- [Divergence theorem on a bounded domain in three dimensions](../../real-functions/multivariable-calculus/integration-in-several-variables/divergence-theorem-on-a-bounded-domain-with-c1-boundary.md) — fields defined on a neighbourhood of the closure.
- [Gauss's theorem in geometric calculus](../../../LinearAlgebra/bilinear-and-quadratic-forms/clifford-algebras-and-spin-geometry/geometric-algebra-and-calculus/unification-of-green-stokes-divergence-and-cauchy-theorems.md) — item 1, in dimensions at least two.
- [Divergence theorem for the six faces of a box](../../../Physics/fields-electromagnetism/electromagnetic-fields-and-waves/charge-conservation-through-the-faces-of-a-box/sum-box-outward-flux-eq-integral-diverge.md)

## Sources

- John K. Hunter states the divergence theorem for bounded open sets with $C^1$ boundary and fields in $C^1(\overline U)$ in *Notes on Partial Differential Equations*, UC Davis, June 18, 2014, §1.12, Theorem 1.46, p. 17 (not read; unverified). For the outward normal, see §1.10.3, p. 16 (not read; unverified).
