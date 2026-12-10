/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

/-
Portions of this file are adapted from:

`FormalConjectures/ErdosProblems/353.lean` (the definition `isoscelesTriangle` and the statement
of the theorem):
Copyright 2026 The Formal Conjectures Authors.
Licensed under the Apache License, Version 2.0 (https://www.apache.org/licenses/LICENSE-2.0).
Authors: The Formal Conjectures Authors.
-/

module

public import Mathlib.Analysis.Normed.Lp.MeasurableSpace
public import Mathlib.MeasureTheory.Measure.Haar.OfBasis
public import MathlibExt.Geometry.TwoD
import MathlibExt.MeasureTheory.Measure.Lebesgue.TriangleArea
import Mathlib.MeasureTheory.Constructions.HaarToSphere
import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace


/-!
# Isosceles triangles of area one

Every measurable subset of the Euclidean plane of infinite measure contains the vertices
of an isosceles triangle of area one. The proof takes a compact subset of positive measure
and rotates points around a distant point by an angle depending on their distance from it.
Generalized polar coordinates show that this map preserves measure. Its displacement tends
to zero as the center recedes, giving an overlap with the compact subset.

Sources:
- J. Koizumi, Isosceles trapezoids of unit area with vertices in sets of infinite planar measure,
  Proc. Amer. Math. Soc. 153 (2025), 4753–4758, Theorem 1. https://arxiv.org/abs/2501.01914
- T. F. Bloom, Erdős Problems, Problem #353. https://www.erdosproblems.com/353

Source record `FC-ErdosProblem353`, ported from FormalConjectures `ErdosProblems/353.lean`.
-/

@[expose] public section

open EuclideanGeometry MeasureTheory
open scoped EuclideanSpace

namespace MathlibExt.Geometry.ErdosProblem353Wanted

open Metric Set
open scoped Pointwise

/-- Infinite-measure sets contain area-1 isosceles triangles. -/
def isoscelesTriangle : Prop :=
  ∀ A : Set ℝ², MeasurableSet A → volume A = ⊤ →
    ∃ a ∈ A, ∃ b ∈ A, ∃ c ∈ A,
      IsIsosceles a b c ∧
      volume (convexHull ℝ {a, b, c}) = 1

local notation "planeO" => (positiveOrientation : Orientation ℝ ℝ² (Fin 2))
private noncomputable def sphereEquiv (f : ℝ² ≃ₗᵢ[ℝ] ℝ²) :
    sphere (0 : ℝ²) 1 ≃ₜ sphere (0 : ℝ²) 1 where
  toFun x := ⟨f x, by simpa only [Metric.mem_sphere, dist_zero_right, f.norm_map] using x.property⟩
  invFun x := ⟨f.symm x, by
    simpa only [Metric.mem_sphere, dist_zero_right, f.symm.norm_map] using x.property⟩
  left_inv x := Subtype.ext (f.symm_apply_apply x)
  right_inv x := Subtype.ext (f.apply_symm_apply x)
  continuous_toFun := (f.continuous.comp continuous_subtype_val).subtype_mk _
  continuous_invFun := (f.symm.continuous.comp continuous_subtype_val).subtype_mk _
private lemma sphereEquiv_preserving (f : ℝ² ≃ₗᵢ[ℝ] ℝ²) :
    MeasurePreserving (sphereEquiv f) volume.toSphere volume.toSphere := by
  refine ⟨(sphereEquiv f).measurable, ?_⟩
  ext s hs
  rw [Measure.map_apply (sphereEquiv f).measurable hs,
    Measure.toSphere_apply' _ ((sphereEquiv f).measurable hs),
    Measure.toSphere_apply' _ hs]
  congr 1
  have hcone : f ⁻¹' (Ioo (0 : ℝ) 1 • ((↑) '' s)) =
      Ioo (0 : ℝ) 1 • ((↑) '' ((sphereEquiv f) ⁻¹' s)) := by
    ext x
    constructor
    · rintro ⟨r, hr, y, ⟨u, hu, rfl⟩, he⟩
      refine ⟨r, hr, f.symm u, ⟨(sphereEquiv f).symm u, ?_, rfl⟩, ?_⟩
      · change sphereEquiv f ((sphereEquiv f).symm u) ∈ s
        simpa using hu
      · simpa using congrArg f.symm he
    · rintro ⟨r, hr, y, ⟨u, hu, rfl⟩, rfl⟩
      refine ⟨r, hr, f u, ⟨sphereEquiv f u, hu, rfl⟩, ?_⟩
      exact (f.map_smul r u).symm
  rw [← hcone]
  calc
    volume (f ⁻¹' (Ioo (0 : ℝ) 1 • ((↑) '' s))) =
        Measure.map f volume (Ioo (0 : ℝ) 1 • ((↑) '' s)) :=
      (f.toHomeomorph.measurableEmbedding.map_apply _ _).symm
    _ = _ := by rw [f.measurePreserving.map_eq]
private noncomputable def twist (θ : ℝ → ℝ) (x : ℝ²) : ℝ² :=
  (planeO).rotation (θ ‖x‖) x
private lemma twist_norm (θ : ℝ → ℝ) (x : ℝ²) : ‖twist θ x‖ = ‖x‖ :=
  ((planeO).rotation (θ ‖x‖)).norm_map x
private lemma twist_measurable (θ : ℝ → ℝ) (hθ : Measurable θ) : Measurable (twist θ) := by
  change Measurable fun x : ℝ² ↦ Real.cos (θ ‖x‖) • x +
    Real.sin (θ ‖x‖) • (planeO).rightAngleRotation x
  exact ((Real.continuous_cos.measurable.comp (hθ.comp measurable_norm)).smul measurable_id).add
    ((Real.continuous_sin.measurable.comp (hθ.comp measurable_norm)).smul
      (planeO).rightAngleRotation.continuous.measurable)
private noncomputable def twistEquiv (θ : ℝ → ℝ) (hθ : Measurable θ) : ℝ² ≃ᵐ ℝ² where
  toFun := twist θ
  invFun := twist (fun r ↦ -θ r)
  left_inv x := by
    rw [twist, twist_norm]
    rw [Real.Angle.coe_neg, ← Orientation.rotation_symm]
    exact ((planeO).rotation (θ ‖x‖)).symm_apply_apply x
  right_inv x := by
    rw [twist, twist_norm]
    change (planeO).rotation (θ ‖x‖) ((planeO).rotation ((-θ ‖x‖ : ℝ) : Real.Angle) x) = x
    rw [Real.Angle.coe_neg, ← Orientation.rotation_symm]
    exact ((planeO).rotation (θ ‖x‖)).apply_symm_apply x
  measurable_toFun := twist_measurable θ hθ
  measurable_invFun := twist_measurable (fun r : ℝ ↦ -θ r) (measurable_neg.comp hθ)
private lemma twist_preserving (θ : ℝ → ℝ) (hθ : Measurable θ) :
    MeasurePreserving (twist θ) := by
  let S := sphere (0 : ℝ²) 1
  let R := Ioi (0 : ℝ)
  let μ := (volume : Measure ℝ²).toSphere
  let ν := Measure.volumeIoiPow (Module.finrank ℝ ℝ² - 1)
  let P := homeomorphUnitSphereProd ℝ²
  let F : S × R → S × R := fun p ↦ (sphereEquiv ((planeO).rotation (θ p.2)) p.1, p.2)
  have hgm : Measurable fun p : R × S ↦ sphereEquiv ((planeO).rotation (θ p.1)) p.2 := by
    refine Measurable.subtype_mk ?_
    change Measurable fun p : R × S ↦ Real.cos (θ p.1) • (p.2 : ℝ²) +
      Real.sin (θ p.1) • (planeO).rightAngleRotation (p.2 : ℝ²)
    have hr : Measurable fun p : R × S ↦ θ p.1 :=
      hθ.comp (measurable_subtype_coe.comp measurable_fst)
    have hu : Measurable fun p : R × S ↦ (p.2 : ℝ²) :=
      measurable_subtype_coe.comp measurable_snd
    exact ((Real.continuous_cos.measurable.comp hr).smul hu).add
      ((Real.continuous_sin.measurable.comp hr).smul
        ((planeO).rightAngleRotation.continuous.measurable.comp hu))
  have hskew : MeasurePreserving
      (fun p : R × S ↦ (p.1, sphereEquiv ((planeO).rotation (θ p.1)) p.2)) (ν.prod μ) (ν.prod μ) :=
    (MeasurePreserving.id ν).skew_product hgm (Filter.Eventually.of_forall fun r ↦
      (sphereEquiv_preserving ((planeO).rotation (θ r))).map_eq)
  have hF : MeasurePreserving F (μ.prod ν) (μ.prod ν) :=
    (Measure.measurePreserving_swap (μ := ν) (ν := μ)).comp
      (hskew.comp (Measure.measurePreserving_swap (μ := μ) (ν := ν)))
  have hP : MeasurePreserving P (volume.comap ((↑) : ({0}ᶜ : Set ℝ²) → ℝ²)) (μ.prod ν) :=
    Measure.measurePreserving_homeomorphUnitSphereProd volume
  have hPi := MeasurePreserving.symm P.toMeasurableEquiv hP
  have hcoe : MeasurePreserving ((↑) : ({0}ᶜ : Set ℝ²) → ℝ²)
      (volume.comap ((↑) : ({0}ᶜ : Set ℝ²) → ℝ²)) volume := by
    refine ⟨measurable_subtype_coe, ?_⟩
    rw [map_comap_subtype_coe (measurableSet_singleton 0).compl,
      restrict_compl_singleton]
  have hl := hcoe.comp (hPi.comp (hF.comp hP))
  have heq : ((↑) ∘ P.symm ∘ F ∘ P) = twist θ ∘ ((↑) : ({0}ᶜ : Set ℝ²) → ℝ²) := by
    funext x
    simp only [Function.comp_apply, P, F, homeomorphUnitSphereProd_symm_apply_coe,
      homeomorphUnitSphereProd_apply_snd_coe]
    change ‖(x : ℝ²)‖ • (planeO).rotation (θ ‖(x : ℝ²)‖)
      (((homeomorphUnitSphereProd ℝ²) x).1 : ℝ²) = twist θ (x : ℝ²)
    rw [homeomorphUnitSphereProd_apply_fst_coe]
    change ‖(x : ℝ²)‖ • (planeO).rotation (θ ‖(x : ℝ²)‖)
      (‖(x : ℝ²)‖⁻¹ • (x : ℝ²)) = twist θ (x : ℝ²)
    rw [map_smul, smul_smul, mul_inv_cancel₀, one_smul]
    · rfl
    · exact norm_ne_zero_iff.mpr (by simpa only [mem_compl_iff, mem_singleton_iff] using x.property)
  change MeasurePreserving (((↑) : ({0}ᶜ : Set ℝ²) → ℝ²) ∘ P.symm ∘ F ∘ P)
    (volume.comap ((↑) : ({0}ᶜ : Set ℝ²) → ℝ²)) volume at hl
  rw [heq] at hl
  refine ⟨twist_measurable θ hθ, ?_⟩
  calc
    Measure.map (twist θ) volume = Measure.map (twist θ)
        (Measure.map ((↑) : ({0}ᶜ : Set ℝ²) → ℝ²) (volume.comap ((↑) : ({0}ᶜ : Set ℝ²) → ℝ²))) :=
      congrArg (Measure.map (twist θ)) hcoe.map_eq.symm
    _ = _ := by rw [Measure.map_map (twist_measurable θ hθ) measurable_subtype_coe]; exact hl.map_eq
private noncomputable def unitAreaAngle (r : ℝ) : ℝ := Real.arcsin (2 / r ^ 2)
private lemma unitAreaAngle_measurable : Measurable unitAreaAngle :=
  Real.continuous_arcsin.measurable.comp (measurable_const.div (measurable_id.pow_const 2))
private lemma unitAreaAngle_sin (r : ℝ) (hr : 2 ≤ r ^ 2) :
    Real.sin (unitAreaAngle r) = 2 / r ^ 2 := by
  have hpos : 0 < r ^ 2 := by linarith
  exact Real.sin_arcsin (le_trans (by norm_num : (-1 : ℝ) ≤ 0) (by positivity))
    ((div_le_one hpos).2 hr)
private noncomputable def areaTwist (c x : ℝ²) : ℝ² := c + twist unitAreaAngle (x - c)
private lemma areaTwist_preserving (c : ℝ²) : MeasurePreserving (areaTwist c) := by
  change MeasurePreserving ((fun x : ℝ² ↦ c + x) ∘ twist unitAreaAngle ∘ (fun x : ℝ² ↦ x - c))
  exact (measurePreserving_add_left volume c).comp
    ((twist_preserving unitAreaAngle unitAreaAngle_measurable).comp
      (by simpa only [sub_eq_add_neg] using measurePreserving_add_right volume (-c)))
private lemma areaTwist_dist (c x : ℝ²) : dist (areaTwist c x) c = dist x c := by
  simp only [dist_eq_norm_sub, areaTwist, add_sub_cancel_left, twist_norm]
private lemma areaTwist_displacement (c x : ℝ²) (hr : 2 ≤ ‖x - c‖ ^ 2) :
    dist (areaTwist c x) x ≤ 4 / ‖x - c‖ := by
  let r := ‖x - c‖
  let θ := unitAreaAngle r
  have hrpos : 0 < r := by
    have hnonneg : 0 ≤ r := norm_nonneg _
    nlinarith
  have hsin : Real.sin θ = 2 / r ^ 2 := unitAreaAngle_sin r hr
  have hsinpos : 0 ≤ Real.sin θ := by rw [hsin]; positivity
  have hcos : 0 ≤ Real.cos θ := Real.cos_arcsin_nonneg _
  have hdiff : 1 - Real.cos θ ≤ Real.sin θ := by
    nlinarith [Real.sin_sq_add_cos_sq θ, mul_nonneg hcos hsinpos]
  have heq : areaTwist c x - x =
      (Real.cos θ - 1) • (x - c) + Real.sin θ • (planeO).rightAngleRotation (x - c) := by
    simp only [areaTwist, twist, Orientation.rotation_apply, Real.Angle.cos_coe, Real.Angle.sin_coe]
    dsimp [θ, r]
    module
  calc
    dist (areaTwist c x) x = ‖areaTwist c x - x‖ := dist_eq_norm_sub _ _
    _ ≤ ‖(Real.cos θ - 1) • (x - c)‖ +
        ‖Real.sin θ • (planeO).rightAngleRotation (x - c)‖ := by rw [heq]; exact norm_add_le _ _
    _ = (1 - Real.cos θ) * r + Real.sin θ * r := by
      rw [norm_smul, norm_smul, Real.norm_eq_abs, Real.norm_eq_abs,
        abs_of_nonpos (sub_nonpos.mpr (Real.cos_le_one θ)), abs_of_nonneg hsinpos,
        LinearIsometryEquiv.norm_map]
      dsimp [r]
      ring
    _ ≤ 2 * Real.sin θ * r := by nlinarith
    _ = 4 / r := by rw [hsin]; field_simp; ring
private lemma volume_triangle_eq_abs_oriented (a b c : ℝ²) :
    (volume (convexHull ℝ ({a, b, c} : Set ℝ²))).toReal = |orientedTriangleArea a b c| := by
  have hdet : (b - a).ofLp 0 * (c - a).ofLp 1 - (b - a).ofLp 1 * (c - a).ofLp 0 =
      Matrix.det !![a 0, b 0, c 0; a 1, b 1, c 1; 1, 1, 1] := by
    simp [Matrix.det_fin_three, PiLp.sub_apply]
    ring
  rw [toReal_volume_convexHull_triangle, orientedTriangleArea_eq_det, abs_div, hdet]
  norm_num
private lemma areaTwist_triangle (c x : ℝ²) (hr : 2 ≤ ‖x - c‖ ^ 2) :
    IsIsosceles x (areaTwist c x) c ∧
      volume (convexHull ℝ ({x, areaTwist c x, c} : Set ℝ²)) = 1 := by
  have hsin := unitAreaAngle_sin ‖x - c‖ hr
  have harea : orientedTriangleArea x (areaTwist c x) c = 1 := by
    simp only [orientedTriangleArea, vsub_eq_sub, areaTwist, add_sub_cancel_left, twist,
      Orientation.rotation_apply, Real.Angle.cos_coe, Real.Angle.sin_coe,
      map_add, map_smul, smul_eq_mul,
      Orientation.areaForm_apply_self, Orientation.areaForm_rightAngleRotation_right,
      real_inner_self_eq_norm_sq, mul_zero, zero_add]
    rw [hsin]
    have hpos : 0 < ‖x - c‖ ^ 2 := by linarith
    have hn : ‖x - c‖ ≠ 0 := by intro h; simp [h] at hpos
    field_simp [hn]
  refine ⟨Or.inr (Or.inl ?_), ?_⟩
  · rw [areaTwist_dist, dist_comm c x]
  · have h := volume_triangle_eq_abs_oriented x (areaTwist c x) c
    rw [harea, abs_one] at h
    exact (ENNReal.toReal_eq_one_iff _).mp h
private lemma areaTwist_embedding (c : ℝ²) : MeasurableEmbedding (areaTwist c) := by
  have h := (Homeomorph.addLeft c).measurableEmbedding.comp
    ((twistEquiv unitAreaAngle unitAreaAngle_measurable).measurableEmbedding.comp
      (Homeomorph.addRight (-c)).measurableEmbedding)
  convert h using 1
  funext x
  change c + twist unitAreaAngle (x - c) = c + twist unitAreaAngle (x + -c)
  rw [sub_eq_add_neg]
/--
Resolved true: Every formalized target is proved. Koizumi (arXiv:2501.01914, Proc. Amer. Math.
Soc.) proved that every measurable planar set of infinite measure contains the vertices of an
isosceles trapezoid, an isosceles triangle, and a right-angled triangle of area 1; Kovač and
Predojević (arXiv:2412.11725) proved the cyclic-quadrilateral case. Their negative answer for
convex polygons with congruent sides concerns a source variant that is not formalized here
(erdosproblems.com/353, checked 2026-10-22: proved (Lean)). This target holds: Koizumi
(arXiv:2501.01914) gives the affirmative answer for isosceles triangles: such a set contains the
vertices of an isosceles triangle of area 1. Source: Junnosuke Koizumi, Isosceles trapezoids of
unit area with vertices in sets of infinite planar measure, arXiv:2501.01914 (trapezoid,
isosceles-triangle, and right-triangle parts), Proc. Amer. Math. Soc. 153 (2025), 4753–4758,
https://arxiv.org/abs/2501.01914; Kovač–Predojević [KoPr24], Polygons of unit area with vertices
in sets of infinite planar measure, arXiv:2412.11725 (cyclic-quadrilateral positive and
congruent-sides negative parts), https://arxiv.org/abs/2412.11725. Moved from
`OpenConjectures/Geometry/ErdosProblem353`.
-/
public theorem isoscelesTriangle_holds : isoscelesTriangle := by
  intro A hA hvol
  obtain ⟨K, hKA, hKc, hKpos⟩ := hA.exists_lt_isCompact
    (by rw [hvol]; exact ENNReal.zero_lt_top)
  obtain ⟨U, hKU, hUo, hUvol⟩ := K.exists_isOpen_lt_add (μ := volume)
    hKc.measure_lt_top.ne hKpos.ne'
  obtain ⟨δ, hδ, hδU⟩ := hKc.exists_thickening_subset_open hUo hKU
  obtain ⟨M, hM⟩ := hKc.isBounded.exists_norm_le
  have hnb : ¬ Bornology.IsBounded A := by
    intro hb
    exact (hb.measure_lt_top (μ := volume)).ne hvol
  obtain ⟨c, hcA, hc⟩ : ∃ c ∈ A, M + 4 / δ + 2 < ‖c‖ := by
    by_contra! h
    exact hnb (isBounded_iff_forall_norm_le.mpr ⟨M + 4 / δ + 2, h⟩)
  have hfar (x : ℝ²) (hx : x ∈ K) : 4 / δ + 2 < ‖x - c‖ := by
    have hnorm : ‖c‖ ≤ ‖x - c‖ + ‖x‖ := by
      simpa only [sub_add_cancel, norm_sub_rev] using norm_add_le (c - x) x
    linarith [hM x hx]
  have hsq (x : ℝ²) (hx : x ∈ K) : 2 ≤ ‖x - c‖ ^ 2 := by
    have hdiv : 0 < 4 / δ := by positivity
    nlinarith [hfar x hx]
  have hTU : areaTwist c '' K ⊆ U := by
    rintro y ⟨x, hx, rfl⟩
    apply hδU
    apply Metric.mem_thickening_iff.mpr
    refine ⟨x, hx, ?_⟩
    have hr : 0 < ‖x - c‖ := by linarith [hfar x hx, show 0 < 4 / δ by positivity]
    have hsmall : 4 / ‖x - c‖ < δ := by
      apply (div_lt_iff₀ hr).2
      have h := (div_lt_iff₀ hδ).1 (show 4 / δ < ‖x - c‖ by linarith [hfar x hx])
      linarith
    exact (areaTwist_displacement c x (hsq x hx)).trans_lt hsmall
  have hmeasure : volume (areaTwist c '' K) = volume K := by
    symm
    simpa only [Set.preimage_image_eq _ (areaTwist_embedding c).injective] using
      (areaTwist_preserving c).measure_preimage_emb (areaTwist_embedding c) (areaTwist c '' K)
  obtain ⟨y, hyK, hyT⟩ := nonempty_inter_of_measure_lt_add volume
    ((areaTwist_embedding c).measurableSet_image.mpr hKc.isClosed.measurableSet)
    hKU hTU (by rwa [hmeasure])
  obtain ⟨x, hxK, rfl⟩ := hyT
  exact ⟨x, hKA hxK, areaTwist c x, hKA hyK, c, hcA, areaTwist_triangle c x (hsq x hxK)⟩

end MathlibExt.Geometry.ErdosProblem353Wanted
