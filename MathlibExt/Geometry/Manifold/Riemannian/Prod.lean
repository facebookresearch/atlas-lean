/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Geometry.Manifold.Riemannian.MetricOfSmoothPairings

import Mathlib.Geometry.Manifold.ContMDiffMFDeriv
import Mathlib.Geometry.Manifold.MFDeriv.SpecificFunctions

/-!
# Riemannian product metrics

Let `M₁` and `M₂` be Hausdorff smooth manifolds with finite-dimensional models, carrying smooth
Riemannian metrics `g₁` and `g₂`. This file constructs the product metric on `M₁ × M₂`, with model
`I₁.prod I₂`: the tangent space of `M₁ × M₂` at `x` is `E₁ × E₂`, and the product metric pairs
`v` and `w` to `g₁ (v.1, w.1) + g₂ (v.2, w.2)`, the first components paired at `x.1` and the
second ones at `x.2`.

* `Bundle.ContMDiffRiemannianMetric.prod g₁ g₂`: the product metric, a smooth Riemannian metric
  in the sense of `Bundle.ContMDiffRiemannianMetric`, with `prod_inner_apply`.
* `Bundle.ContMDiffRiemannianMetric.contMDiff_inner_comp_tangentMap`: the inner products of a
  smooth metric along a smooth map, of the images under its tangent map of smooth vector fields,
  are smooth. For the projections `M₁ × M₂ → M₁` and `M₁ × M₂ → M₂` this gives the smoothness of
  the product metric.
* `Bundle.ContMDiffRiemannianMetric.prod_inner_inl`, `prod_inner_inr` and `prod_inner_inl_inr`:
  on vectors tangent to the first factor (second component `0`), the product metric is `g₁`, and
  similarly for the second factor; vectors tangent to the two factors are orthogonal.

The product metric is obtained from `Bundle.ContMDiffRiemannianMetric.ofContMDiffPairing`. The
smoothness of its pairings of smooth vector fields `X` and `Y` reduces, through Mathlib's
`mfderiv_fst` and `mfderiv_snd`, to the smoothness of the tangent maps of the projections
composed with `X` and `Y`.

## References

* J. M. Lee, *Introduction to Riemannian Manifolds*, 2nd ed., Graduate Texts in Mathematics 176,
  Springer, 2018, Chapter 2 (product metrics).
* Adapted from a Lean formalization by Tsutomu Okano (toskua).
-/

@[expose] public section

open Bundle

open scoped Manifold ContDiff

noncomputable section

namespace Bundle.ContMDiffRiemannianMetric

variable {E₁ : Type*} [NormedAddCommGroup E₁] [NormedSpace ℝ E₁]
  {H₁ : Type*} [TopologicalSpace H₁] {I₁ : ModelWithCorners ℝ E₁ H₁}
  {M₁ : Type*} [TopologicalSpace M₁] [ChartedSpace H₁ M₁] [IsManifold I₁ ∞ M₁]
  {E₂ : Type*} [NormedAddCommGroup E₂] [NormedSpace ℝ E₂]
  {H₂ : Type*} [TopologicalSpace H₂] {I₂ : ModelWithCorners ℝ E₂ H₂}
  {M₂ : Type*} [TopologicalSpace M₂] [ChartedSpace H₂ M₂] [IsManifold I₂ ∞ M₂]

/-! ### Inner products along smooth maps -/

section Along

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]

/-- Let `g` be a smooth Riemannian metric on `M₁` and `f : M → M₁` a smooth map. For smooth vector
fields `X` and `Y` on `M`, the inner product `g (df X, df Y)` of their images under the tangent map
of `f`, taken at `f x`, is a smooth function of `x`. -/
theorem contMDiff_inner_comp_tangentMap
    (g : ContMDiffRiemannianMetric I₁ ∞ E₁ (fun x : M₁ ↦ TangentSpace I₁ x))
    {f : M → M₁} (hf : ContMDiff I I₁ ∞ f) {X Y : (x : M) → TangentSpace I x}
    (hX : CMDiff ∞ (T% X)) (hY : CMDiff ∞ (T% Y)) :
    CMDiff ∞ fun x ↦ g.inner (f x) (mfderiv I I₁ f x (X x)) (mfderiv I I₁ f x (Y x)) := by
  have hT : ContMDiff I.tangent I₁.tangent ∞ (tangentMap I I₁ f) :=
    hf.contMDiff_tangentMap (by simp)
  have hX' : ContMDiff I I₁.tangent ∞
      (fun x ↦ TotalSpace.mk' E₁ (f x) (mfderiv I I₁ f x (X x))) :=
    hT.comp hX
  have hY' : ContMDiff I I₁.tangent ∞
      (fun x ↦ TotalSpace.mk' E₁ (f x) (mfderiv I I₁ f x (Y x))) :=
    hT.comp hY
  intro x
  have h : ContMDiffAt I (I₁.prod 𝓘(ℝ)) ∞
      (fun y ↦ TotalSpace.mk' ℝ (E := Trivial M₁ ℝ) (f y)
        (g.inner (f y) (mfderiv I I₁ f y (X y)) (mfderiv I I₁ f y (Y y)))) x :=
    ContMDiffAt.clm_bundle_apply₂ (F₁ := E₁) (F₂ := E₁)
      ((g.contMDiff.comp hf) x) (hX' x) (hY' x)
  simp only [contMDiffAt_totalSpace_iff] at h
  exact h.2

private theorem inner_self_nonneg
    (g : ContMDiffRiemannianMetric I ∞ E (fun x : M ↦ TangentSpace I x))
    (b : M) (v : TangentSpace I b) : 0 ≤ g.inner b v v := by
  rcases eq_or_ne v 0 with rfl | h
  · simp
  · exact (g.pos b v h).le

end Along

/-! ### The product metric -/

variable [T2Space M₁] [FiniteDimensional ℝ E₁] [T2Space M₂] [FiniteDimensional ℝ E₂]

/-- The pointwise bilinear form of the product metric. -/
private def prodBilinForm (g₁ : ContMDiffRiemannianMetric I₁ ∞ E₁ (fun x : M₁ ↦ TangentSpace I₁ x))
    (g₂ : ContMDiffRiemannianMetric I₂ ∞ E₂ (fun x : M₂ ↦ TangentSpace I₂ x)) (x : M₁ × M₂) :
    LinearMap.BilinForm ℝ (TangentSpace (I₁.prod I₂) x) :=
  ((g₁.inner x.1).toLinearMap₁₂.compl₁₂ (LinearMap.fst ℝ E₁ E₂) (LinearMap.fst ℝ E₁ E₂)) +
    ((g₂.inner x.2).toLinearMap₁₂.compl₁₂ (LinearMap.snd ℝ E₁ E₂) (LinearMap.snd ℝ E₁ E₂))

omit [T2Space M₁] [FiniteDimensional ℝ E₁] [T2Space M₂] [FiniteDimensional ℝ E₂] in
private theorem prodBilinForm_apply
    (g₁ : ContMDiffRiemannianMetric I₁ ∞ E₁ (fun x : M₁ ↦ TangentSpace I₁ x))
    (g₂ : ContMDiffRiemannianMetric I₂ ∞ E₂ (fun x : M₂ ↦ TangentSpace I₂ x)) (x : M₁ × M₂)
    (v w : TangentSpace (I₁.prod I₂) x) :
    prodBilinForm g₁ g₂ x v w = g₁.inner x.1 v.1 w.1 + g₂.inner x.2 v.2 w.2 :=
  rfl

/-- The product of smooth Riemannian metrics `g₁` on `M₁` and `g₂` on `M₂`: the smooth Riemannian
metric on `M₁ × M₂` pairing tangent vectors `v` and `w` at `x` to
`g₁ (v.1, w.1) + g₂ (v.2, w.2)`, where the tangent space of `M₁ × M₂` at `x` is `E₁ × E₂`. -/
@[no_expose] def prod (g₁ : ContMDiffRiemannianMetric I₁ ∞ E₁ (fun x : M₁ ↦ TangentSpace I₁ x))
    (g₂ : ContMDiffRiemannianMetric I₂ ∞ E₂ (fun x : M₂ ↦ TangentSpace I₂ x)) :
    ContMDiffRiemannianMetric (I₁.prod I₂) ∞ (E₁ × E₂)
      (fun x : M₁ × M₂ ↦ TangentSpace (I₁.prod I₂) x) :=
  .ofContMDiffPairing (prodBilinForm g₁ g₂)
    (fun x v w ↦ by
      rw [prodBilinForm_apply, prodBilinForm_apply]
      exact congrArg₂ (· + ·) (g₁.symm _ _ _) (g₂.symm _ _ _))
    (fun x v hv ↦ by
      simp only [prodBilinForm_apply]
      have h₁ : 0 ≤ g₁.inner x.1 v.1 v.1 := inner_self_nonneg g₁ x.1 v.1
      have h₂ : 0 ≤ g₂.inner x.2 v.2 v.2 := inner_self_nonneg g₂ x.2 v.2
      by_cases h : v.1 = 0
      · have h2 : v.2 ≠ 0 := fun h2 ↦ hv (Prod.ext h h2)
        exact add_pos_of_nonneg_of_pos h₁ (g₂.pos _ _ h2)
      · exact add_pos_of_pos_of_nonneg (g₁.pos _ _ h) h₂)
    (fun X Y ↦ by
      have h₁ := g₁.contMDiff_inner_comp_tangentMap (f := Prod.fst) contMDiff_fst
        X.contMDiff Y.contMDiff
      have h₂ := g₂.contMDiff_inner_comp_tangentMap (f := Prod.snd) contMDiff_snd
        X.contMDiff Y.contMDiff
      simp only [mfderiv_fst, mfderiv_snd] at h₁ h₂
      exact h₁.add h₂)

/-- The inner product of the product metric at `x` pairs `v` and `w` to
`g₁ (v.1, w.1) + g₂ (v.2, w.2)`. -/
@[simp]
theorem prod_inner_apply (g₁ : ContMDiffRiemannianMetric I₁ ∞ E₁ (fun x : M₁ ↦ TangentSpace I₁ x))
    (g₂ : ContMDiffRiemannianMetric I₂ ∞ E₂ (fun x : M₂ ↦ TangentSpace I₂ x)) (x : M₁ × M₂)
    (v w : TangentSpace (I₁.prod I₂) x) :
    (prod g₁ g₂).inner x v w = g₁.inner x.1 v.1 w.1 + g₂.inner x.2 v.2 w.2 := by
  unfold prod
  exact ofContMDiffPairing_inner_apply _ _ _ _ x v w

/-- On vectors tangent to the first factor, the product metric is the metric of the first
factor. -/
theorem prod_inner_inl (g₁ : ContMDiffRiemannianMetric I₁ ∞ E₁ (fun x : M₁ ↦ TangentSpace I₁ x))
    (g₂ : ContMDiffRiemannianMetric I₂ ∞ E₂ (fun x : M₂ ↦ TangentSpace I₂ x)) (x : M₁ × M₂)
    (v w : E₁) :
    (prod g₁ g₂).inner x (show TangentSpace (I₁.prod I₂) x from (v, 0))
      (show TangentSpace (I₁.prod I₂) x from (w, 0)) = g₁.inner x.1 v w := by
  rw [prod_inner_apply]
  change g₁.inner x.1 v w + g₂.inner x.2 (0 : TangentSpace I₂ x.2) 0 = _
  simp

/-- On vectors tangent to the second factor, the product metric is the metric of the second
factor. -/
theorem prod_inner_inr (g₁ : ContMDiffRiemannianMetric I₁ ∞ E₁ (fun x : M₁ ↦ TangentSpace I₁ x))
    (g₂ : ContMDiffRiemannianMetric I₂ ∞ E₂ (fun x : M₂ ↦ TangentSpace I₂ x)) (x : M₁ × M₂)
    (v w : E₂) :
    (prod g₁ g₂).inner x (show TangentSpace (I₁.prod I₂) x from (0, v))
      (show TangentSpace (I₁.prod I₂) x from (0, w)) = g₂.inner x.2 v w := by
  rw [prod_inner_apply]
  change g₁.inner x.1 (0 : TangentSpace I₁ x.1) 0 + g₂.inner x.2 v w = _
  simp

/-- Vectors tangent to the first factor are orthogonal to vectors tangent to the second factor
for the product metric. -/
theorem prod_inner_inl_inr (g₁ : ContMDiffRiemannianMetric I₁ ∞ E₁ (fun x : M₁ ↦ TangentSpace I₁ x))
    (g₂ : ContMDiffRiemannianMetric I₂ ∞ E₂ (fun x : M₂ ↦ TangentSpace I₂ x)) (x : M₁ × M₂) (v : E₁)
    (w : E₂) : (prod g₁ g₂).inner x (show TangentSpace (I₁.prod I₂) x from (v, 0))
      (show TangentSpace (I₁.prod I₂) x from (0, w)) = 0 := by
  rw [prod_inner_apply]
  change g₁.inner x.1 (show TangentSpace I₁ x.1 from v) 0 +
    g₂.inner x.2 0 (show TangentSpace I₂ x.2 from w) = 0
  simp only [map_zero, zero_add]
  rfl

end Bundle.ContMDiffRiemannianMetric
