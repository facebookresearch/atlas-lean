/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Geometry.Spherical.Trigonometry
public import Mathlib.MeasureTheory.Constructions.HaarToSphere
public import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace
public import Mathlib.Analysis.InnerProductSpace.Adjoint

import Mathlib.Analysis.Analytic.Order
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Periodic
import Mathlib.MeasureTheory.Integral.IntervalIntegral.IntegrationByParts
import Mathlib.Analysis.InnerProductSpace.Projection.Reflection
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Analysis.SpecialFunctions.PolarCoord

/-!
# Girard's theorem: the area of a spherical triangle

The area of a spherical triangle with angles `α`, `β`, `γ` is its angle excess `α + β + γ - π`.
Area on the unit sphere of `EuclideanSpace ℝ (Fin 3)` is Mathlib's `Measure.toSphere` of the
Lebesgue measure, for which the area of a measurable set `s` is three times the volume of the
cone `Set.Ioo 0 1 • s`.

The proof first computes, in spherical coordinates, the area of a lune (the intersection of two
closed hemispheres), which is twice its angle; a general lune is moved to a standard one by a
linear isometry, which preserves the area. The three lunes bounded by pairs of sides of a triangle,
together with their antipodal lunes, cover the sphere once, and the triangle and its antipodal
triangle three times, up to the null set of the three great circles; comparing areas gives the
result.

The final section computes the height distribution of the same surface measure and the planar
projection of normalized area. In contrast to a lune, a zone is cut out by parallel planes.

## Main results

* `InnerProductGeometry.toSphere_lune`: the lune `{p | 0 ≤ ⟪p, n⟫ ∧ 0 ≤ ⟪p, m⟫}` of two
  non-parallel normals `n`, `m` has area `2 (π - angle n m)`.
* `InnerProductGeometry.SphericalTriangle.toSphere_region`: **Girard's theorem**, the closed
  spherical triangle `T.region` has area `T.alpha + T.beta + T.gamma - π`.

## References

* J. G. Ratcliffe, *Foundations of Hyperbolic Manifolds*, Graduate Texts in Mathematics 149,
  Springer, §2.5.
* Adapted from a Lean formalization by Tsutomu Okano (toskua).
-/

@[expose] public section

noncomputable section

open InnerProductGeometry MeasureTheory Metric
open scoped RealInnerProductSpace Matrix ENNReal Pointwise

local notation "V3" => EuclideanSpace ℝ (Fin 3)

namespace InnerProductGeometry

open EuclideanSpace (cross)

private lemma norm_toLp_three_sq (a b c : ℝ) :
    ‖(!₂[a, b, c] : V3)‖ ^ 2 = a ^ 2 + b ^ 2 + c ^ 2 := by
  simp [EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_three]

private lemma inner_toLp_three (a b c d e f : ℝ) :
    ⟪(!₂[a, b, c] : V3), !₂[d, e, f]⟫ = a * d + b * e + c * f := by
  simp [EuclideanSpace.inner_eq_ofLp_dotProduct]
  ring

private lemma normalize_smul_of_pos_of_norm_eq_one (r : ℝ) (x : V3) (hr : 0 < r) (hx : ‖x‖ = 1) :
    NormedSpace.normalize (r • x) = x := by
  rw [NormedSpace.normalize_smul_of_pos hr, NormedSpace.normalize_eq_self_of_norm_eq_one hx]

private def triangleRegion (T : SphericalTriangle) : Set V3 :=
  {p | ‖p‖ = 1 ∧ 0 ≤ ⟪p, cross T.x T.y⟫ ∧ 0 ≤ ⟪p, cross T.y T.z⟫ ∧
    0 ≤ ⟪p, cross T.z T.x⟫}

private def sphereCoordinates (phi theta : ℝ) : V3 :=
  !₂[Real.cos phi, Real.sin phi * Real.cos theta, Real.sin phi * Real.sin theta]

private def unitSphereSet : Set V3 := {p | ‖p‖ = 1}

private def hemisphere (n : V3) : Set V3 := {p | ‖p‖ = 1 ∧ 0 ≤ ⟪p, n⟫}

private def geometricLune (n m : V3) : Set V3 := hemisphere n ∩ hemisphere m

private def geometricLuneAngle (n m : V3) : ℝ := Real.pi - angle n m

private def antipodalRegion (region : Set V3) : Set V3 := {p | -p ∈ region}

private def triangleBoundary (T : SphericalTriangle) : Set V3 :=
  {p | ⟪p, cross T.y T.z⟫ = 0 ∨ ⟪p, cross T.z T.x⟫ = 0 ∨ ⟪p, cross T.x T.y⟫ = 0}

private lemma hemisphere_isClosed (n : V3) : IsClosed (hemisphere n) := by
  change IsClosed ({p : V3 | ‖p‖ = 1} ∩ {p : V3 | 0 ≤ ⟪p, n⟫})
  exact (isClosed_eq continuous_norm continuous_const).inter
    (isClosed_le continuous_const (by fun_prop))

private lemma geometricLune_measurableSet (n m : V3) : MeasurableSet (geometricLune n m) :=
  ((hemisphere_isClosed n).inter (hemisphere_isClosed m)).measurableSet

private lemma triangleRegion_measurableSet (T : SphericalTriangle) : MeasurableSet
    (triangleRegion T) := by
  have hs : IsClosed {p : V3 | ‖p‖ = 1} := isClosed_eq continuous_norm continuous_const
  have h₁ : IsClosed {p : V3 | 0 ≤ ⟪p, cross T.x T.y⟫} :=
    isClosed_le continuous_const (by fun_prop)
  have h₂ : IsClosed {p : V3 | 0 ≤ ⟪p, cross T.y T.z⟫} :=
    isClosed_le continuous_const (by fun_prop)
  have h₃ : IsClosed {p : V3 | 0 ≤ ⟪p, cross T.z T.x⟫} :=
    isClosed_le continuous_const (by fun_prop)
  exact (hs.inter (h₁.inter (h₂.inter h₃))).measurableSet

private lemma triangle_lune_angles (T : SphericalTriangle) :
    geometricLuneAngle (cross T.z T.x) (cross T.x T.y) = T.alpha ∧
    geometricLuneAngle (cross T.x T.y) (cross T.y T.z) = T.beta ∧
    geometricLuneAngle (cross T.y T.z) (cross T.z T.x) = T.gamma := by
  obtain ⟨hα, hβ, hγ⟩ := SphericalTriangle.angle_cross_cross T
  simp only [geometricLuneAngle]
  exact ⟨by linarith, by linarith, by linarith⟩

open Classical in
private lemma triangle_lune_indicator_identity (T : SphericalTriangle) (p : V3)
    (hp : p ∉ triangleBoundary T) :
    (if p ∈ geometricLune (cross T.z T.x) (cross T.x T.y) then (1 : ℝ) else 0) +
    (if p ∈ geometricLune (cross T.x T.y) (cross T.y T.z) then (1 : ℝ) else 0) +
    (if p ∈ geometricLune (cross T.y T.z) (cross T.z T.x) then (1 : ℝ) else 0) +
    (if p ∈ antipodalRegion (geometricLune (cross T.z T.x) (cross T.x T.y)) then (1 : ℝ) else 0) +
    (if p ∈ antipodalRegion (geometricLune (cross T.x T.y) (cross T.y T.z)) then (1 : ℝ) else 0) +
    (if p ∈ antipodalRegion (geometricLune (cross T.y T.z) (cross T.z T.x)) then (1 : ℝ) else 0) =
    (if p ∈ unitSphereSet then (1 : ℝ) else 0) +
      2 * (if p ∈ triangleRegion T then (1 : ℝ) else 0) +
      2 * (if p ∈ antipodalRegion (triangleRegion T) then (1 : ℝ) else 0) := by
  have hn₁ : ⟪p, cross T.y T.z⟫ ≠ 0 := by
    intro h; exact hp (Or.inl h)
  have hn₂ : ⟪p, cross T.z T.x⟫ ≠ 0 := by
    intro h; exact hp (Or.inr (Or.inl h))
  have hn₃ : ⟪p, cross T.x T.y⟫ ≠ 0 := by
    intro h; exact hp (Or.inr (Or.inr h))
  by_cases hs : ‖p‖ = 1
  · rcases hn₁.lt_or_gt with h₁ | h₁ <;>
      rcases hn₂.lt_or_gt with h₂ | h₂ <;>
      rcases hn₃.lt_or_gt with h₃ | h₃ <;>
      simp [geometricLune, hemisphere, antipodalRegion, unitSphereSet, triangleRegion,
        hs, inner_neg_left, h₁.le, h₂.le, h₃.le, not_le.mpr h₁, not_le.mpr h₂,
        not_le.mpr h₃] <;> norm_num
  · simp [geometricLune, hemisphere, antipodalRegion, unitSphereSet, triangleRegion, hs]

private def sphericalArea (region : Set V3) : ℝ := by
  classical
  exact ∫ theta in (0 : ℝ)..(2 * Real.pi), ∫ phi in (0 : ℝ)..Real.pi,
    if sphereCoordinates phi theta ∈ region then Real.sin phi else 0

private lemma sphereCoordinates_unit (phi theta : ℝ) : ‖sphereCoordinates phi theta‖ = 1 := by
  apply (sq_eq_sq₀ (norm_nonneg _) (by norm_num : (0 : ℝ) ≤ 1)).mp
  rw [sphereCoordinates, norm_toLp_three_sq]
  calc
    _ = Real.cos phi ^ 2 + Real.sin phi ^ 2 *
        (Real.sin theta ^ 2 + Real.cos theta ^ 2) := by ring
    _ = 1 := by rw [Real.sin_sq_add_cos_sq, mul_one]; exact Real.cos_sq_add_sin_sq phi
    _ = 1 ^ 2 := by norm_num

private def standardLune (alpha : ℝ) : Set V3 :=
  geometricLune !₂[0, 0, 1] !₂[0, Real.sin alpha, -Real.cos alpha]

private lemma standardLune_mem_coordinates (alpha phi theta : ℝ)
    (ha : alpha ∈ Set.Ioo (0 : ℝ) Real.pi) (hs : 0 < Real.sin phi)
    (ht : theta ∈ Set.Ioo (0 : ℝ) (2 * Real.pi)) :
    sphereCoordinates phi theta ∈ standardLune alpha ↔ theta ≤ alpha := by
  have hl : ⟪sphereCoordinates phi theta, (!₂[0, 0, 1] : V3)⟫ =
      Real.sin phi * Real.sin theta := by simp [sphereCoordinates, inner_toLp_three]
  have hu : ⟪sphereCoordinates phi theta,
      (!₂[0, Real.sin alpha, -Real.cos alpha] : V3)⟫ =
      Real.sin phi * Real.sin (alpha - theta) := by
    rw [sphereCoordinates, inner_toLp_three, Real.sin_sub]
    ring
  simp only [standardLune, geometricLune, hemisphere, Set.mem_inter_iff,
    Set.mem_ofPred_eq, sphereCoordinates_unit, hl, hu, true_and]
  constructor
  · rintro ⟨hlower, hupper⟩
    by_contra hnot
    have hgt : alpha < theta := lt_of_not_ge hnot
    by_cases hp : theta ≤ Real.pi
    · have hn : Real.sin (alpha - theta) < 0 :=
        Real.sin_neg_of_neg_of_neg_pi_lt (sub_neg.mpr hgt) (by linarith [ha.1])
      exact (not_le.mpr (mul_neg_of_pos_of_neg hs hn)) hupper
    · have hpos : 0 < Real.sin (theta - Real.pi) :=
        Real.sin_pos_of_pos_of_lt_pi (by linarith) (by linarith [ht.2])
      rw [Real.sin_sub_pi] at hpos
      have hn : Real.sin theta < 0 := by linarith
      exact (not_le.mpr (mul_neg_of_pos_of_neg hs hn)) hlower
  · intro hle
    have hlow : 0 ≤ Real.sin theta :=
      (Real.sin_pos_of_pos_of_lt_pi ht.1 (lt_of_le_of_lt hle ha.2)).le
    have hupp : 0 ≤ Real.sin (alpha - theta) :=
      Real.sin_nonneg_of_nonneg_of_le_pi (sub_nonneg.mpr hle) (by linarith [ha.2, ht.1])
    exact ⟨mul_nonneg hs.le hlow, mul_nonneg hs.le hupp⟩

open Classical in
private lemma standardLune_weighted_preimage (alpha phi theta : ℝ)
    (ha : alpha ∈ Set.Ioo (0 : ℝ) Real.pi)
    (hp : phi ∈ Set.Icc (0 : ℝ) Real.pi)
    (ht : theta ∈ Set.Ioo (0 : ℝ) (2 * Real.pi)) :
    (if sphereCoordinates phi theta ∈ standardLune alpha then Real.sin phi else 0) =
      if theta ≤ alpha then Real.sin phi else 0 := by
  by_cases hs : Real.sin phi = 0
  · simp [hs]
  · have hpos : 0 < Real.sin phi :=
      lt_of_le_of_ne (Real.sin_nonneg_of_mem_Icc hp) (Ne.symm hs)
    rw [standardLune_mem_coordinates alpha phi theta ha hpos ht]

open Classical in
private theorem standardLune_area (alpha : ℝ) (ha : alpha ∈ Set.Ioo (0 : ℝ) Real.pi) :
    sphericalArea (standardLune alpha) = 2 * alpha := by
  have hi (theta : ℝ) (ht : theta ∈ Set.Ioo (0 : ℝ) (2 * Real.pi)) :
      (∫ phi in (0 : ℝ)..Real.pi,
        if sphereCoordinates phi theta ∈ standardLune alpha then Real.sin phi else 0) =
        if theta ≤ alpha then (2 : ℝ) else 0 := by
    calc
      _ = ∫ phi in (0 : ℝ)..Real.pi, if theta ≤ alpha then Real.sin phi else 0 := by
        apply intervalIntegral.integral_congr
        intro phi hp
        rw [Set.uIcc_of_le Real.pi_pos.le] at hp
        exact standardLune_weighted_preimage alpha phi theta ha hp ht
      _ = _ := by split_ifs <;> norm_num
  unfold sphericalArea
  calc
    _ = ∫ theta in (0 : ℝ)..(2 * Real.pi), if theta ≤ alpha then (2 : ℝ) else 0 := by
      apply intervalIntegral.integral_congr_ae
      have hne : ∀ᵐ theta : ℝ ∂volume, theta ≠ 2 * Real.pi := by
        rw [ae_iff]
        simp
      filter_upwards [hne] with theta htheta
      intro ht
      rw [Set.uIoc_of_le (by positivity : (0 : ℝ) ≤ 2 * Real.pi)] at ht
      exact hi theta ⟨ht.1, lt_of_le_of_ne ht.2 htheta⟩
    _ = ∫ _theta in (0 : ℝ)..alpha, (2 : ℝ) := by
      convert intervalIntegral.integral_indicator
        (f := fun _ : ℝ => (2 : ℝ))
        (show alpha ∈ Set.Icc (0 : ℝ) (2 * Real.pi) from
          ⟨ha.1.le, by linarith [ha.2, Real.pi_pos]⟩) using 1
      simp only [Set.indicator_apply, Set.mem_ofPred_eq]
    _ = 2 * alpha := by simp [intervalIntegral.integral_const]; ring

private lemma sphereRegion_area : sphericalArea unitSphereSet = 4 * Real.pi := by
  simp [sphericalArea, unitSphereSet, sphereCoordinates_unit, intervalIntegral.integral_const]
  ring

private lemma sphereCoordinates_antipodal (phi theta : ℝ) :
    sphereCoordinates (Real.pi - phi) (theta + Real.pi) = -sphereCoordinates phi theta := by
  apply WithLp.ofLp_injective
  simp only [sphereCoordinates, WithLp.ofLp_toLp, WithLp.ofLp_neg]
  ext i
  fin_cases i <;> simp [Real.cos_pi_sub, Real.sin_pi_sub, Real.cos_add_pi, Real.sin_add_pi]

private lemma sphereCoordinates_periodic (phi theta : ℝ) :
    sphereCoordinates phi (theta + 2 * Real.pi) = sphereCoordinates phi theta := by
  simp [sphereCoordinates]

open Classical in
private theorem sphericalArea_antipodal (region : Set V3) :
    sphericalArea (antipodalRegion region) = sphericalArea region := by
  let g : ℝ → ℝ := fun theta => ∫ phi in (0 : ℝ)..Real.pi,
    if sphereCoordinates phi theta ∈ region then Real.sin phi else 0
  have hperiod : Function.Periodic g (2 * Real.pi) := by
    intro theta
    simp only [g, sphereCoordinates_periodic]
  have hinner (theta : ℝ) :
      (∫ phi in (0 : ℝ)..Real.pi,
        if sphereCoordinates phi theta ∈ antipodalRegion region then Real.sin phi else 0) =
        g (theta + Real.pi) := by
    calc
      _ = ∫ phi in (0 : ℝ)..Real.pi,
          (fun t => if sphereCoordinates t (theta + Real.pi) ∈ region then Real.sin t else 0)
            (Real.pi - phi) := by
        apply intervalIntegral.integral_congr
        intro phi _
        simp only [antipodalRegion, Set.mem_ofPred_eq,
          sphereCoordinates_antipodal, Real.sin_pi_sub]
        exact if_congr Iff.rfl rfl rfl
      _ = _ := by
        simpa only [sub_self, sub_zero, g] using
          intervalIntegral.integral_comp_sub_left
            (fun t => if sphereCoordinates t (theta + Real.pi) ∈ region then Real.sin t else 0)
            Real.pi (a := 0) (b := Real.pi)
  unfold sphericalArea
  simp only [hinner]
  calc
    _ = ∫ theta in Real.pi..(Real.pi + 2 * Real.pi), g theta := by
      have hshift := intervalIntegral.integral_comp_sub_right g (-Real.pi)
        (a := 0) (b := 2 * Real.pi)
      simp only [sub_neg_eq_add, zero_add] at hshift
      rw [show 2 * Real.pi + Real.pi = Real.pi + 2 * Real.pi by ring] at hshift
      exact hshift
    _ = ∫ theta in (0 : ℝ)..(2 * Real.pi), g theta := by
      simpa only [zero_add] using hperiod.intervalIntegral_add_eq Real.pi 0
    _ = _ := rfl

private def areaSourceMeasure : Measure (ℝ × ℝ) :=
  (volume.restrict (Set.Ioc (0 : ℝ) (2 * Real.pi))).prod
    (volume.restrict (Set.Ioc (0 : ℝ) Real.pi))

open Classical in
private def areaDensity (region : Set V3) (p : ℝ × ℝ) : ℝ :=
  if sphereCoordinates p.2 p.1 ∈ region then Real.sin p.2 else 0

private lemma sphereCoordinates_continuous :
    Continuous (fun p : ℝ × ℝ => sphereCoordinates p.2 p.1) := by
  unfold sphereCoordinates
  fun_prop

open Classical in
private lemma areaDensity_measurable (region : Set V3) (hr : MeasurableSet region) :
    Measurable (areaDensity region) := by
  unfold areaDensity
  exact Measurable.ite (sphereCoordinates_continuous.measurable hr) (by fun_prop) measurable_const

/-- For a measurable region, the area density is integrable over the parameter window
`(t, t + 2π] × (0, π]`, for every starting longitude `t`. -/
private lemma areaDensity_integrable_window (region : Set V3) (hr : MeasurableSet region)
    (t : ℝ) :
    Integrable (areaDensity region) ((volume.restrict (Set.Ioc t (t + 2 * Real.pi))).prod
      (volume.restrict (Set.Ioc (0 : ℝ) Real.pi))) := by
  apply Integrable.of_bound (areaDensity_measurable region hr).aestronglyMeasurable 1
  exact ae_of_all _ fun p => by
    unfold areaDensity
    split_ifs <;> simp [Real.norm_eq_abs, Real.abs_sin_le_one]

open Classical in
private lemma areaDensity_integrable (region : Set V3) (hr : MeasurableSet region) :
    Integrable (areaDensity region) areaSourceMeasure := by
  simpa only [areaSourceMeasure, zero_add] using areaDensity_integrable_window region hr 0

open Classical in
/-- For a measurable region, the spherical area is the integral of the area density over the
parameter window `(t, t + 2π] × (0, π]`, for every starting longitude `t`. -/
private lemma sphericalArea_eq_window_integral (region : Set V3) (hr : MeasurableSet region)
    (t : ℝ) :
    sphericalArea region = ∫ p, areaDensity region p
      ∂(volume.restrict (Set.Ioc t (t + 2 * Real.pi))).prod
        (volume.restrict (Set.Ioc (0 : ℝ) Real.pi)) := by
  let g : ℝ → ℝ := fun theta => ∫ phi in (0 : ℝ)..Real.pi, areaDensity region (theta, phi)
  have hperiod : Function.Periodic g (2 * Real.pi) := by
    intro theta
    simp only [g, areaDensity, sphereCoordinates_periodic]
  rw [integral_prod _ (areaDensity_integrable_window region hr t)]
  simpa only [g, areaDensity, sphericalArea, zero_add,
    intervalIntegral.integral_of_le (by linarith [Real.pi_pos] : t ≤ t + 2 * Real.pi),
    intervalIntegral.integral_of_le (by positivity : (0 : ℝ) ≤ 2 * Real.pi),
    intervalIntegral.integral_of_le Real.pi_pos.le] using
      (hperiod.intervalIntegral_add_eq t 0).symm

open Classical in
private lemma sphericalArea_eq_source_integral (region : Set V3) (hr : MeasurableSet region) :
    sphericalArea region = ∫ p, areaDensity region p ∂areaSourceMeasure := by
  simpa only [areaSourceMeasure, zero_add] using sphericalArea_eq_window_integral region hr 0

private lemma analytic_ae_ne_zero (f : ℝ → ℝ) (hf : AnalyticOnNhd ℝ f Set.univ)
    (x : ℝ) (hx : f x ≠ 0) : ∀ᵐ t : ℝ ∂volume, f t ≠ 0 := by
  have hcod := hf.preimage_zero_mem_codiscreteWithin hx (Set.mem_univ x) isConnected_univ
  have hd : IsDiscrete (f ⁻¹' ({0} : Set ℝ)) := by
    simpa only [Set.inter_univ] using
      isDiscrete_of_codiscreteWithin (U := Set.univ) (s := f ⁻¹' ({0} : Set ℝ))
        (by simpa only [Set.preimage_compl] using hcod)
  have := hd.to_subtype
  have : Countable (f ⁻¹' ({0} : Set ℝ)) :=
    TopologicalSpace.separableSpace_iff_countable.mp inferInstance
  rw [ae_iff]
  simp only [not_not]
  have hset : f ⁻¹' ({0} : Set ℝ) = {a : ℝ | f a = 0} := by ext a; simp
  rw [← hset]
  exact (Set.to_countable (f ⁻¹' ({0} : Set ℝ))).measure_zero (volume : Measure ℝ)

private lemma inner_sphereCoordinates (phi theta : ℝ) (n : V3) :
    ⟪sphereCoordinates phi theta, n⟫ =
      n 0 * Real.cos phi + (n 1 * Real.cos theta + n 2 * Real.sin theta) * Real.sin phi := by
  simp [EuclideanSpace.inner_eq_ofLp_dotProduct, sphereCoordinates, dotProduct, Fin.sum_univ_three]
  ring

private lemma normal_boundary_ae (n : V3) (hn : n ≠ 0) :
    ∀ᵐ p : ℝ × ℝ ∂areaSourceMeasure, ⟪sphereCoordinates p.2 p.1, n⟫ ≠ 0 := by
  have hm : MeasurableSet {p : ℝ × ℝ | ⟪sphereCoordinates p.2 p.1, n⟫ ≠ 0} := by
    change MeasurableSet ({p : ℝ × ℝ | ⟪sphereCoordinates p.2 p.1, n⟫ = 0}ᶜ)
    exact (isClosed_eq (sphereCoordinates_continuous.inner continuous_const)
        continuous_const).measurableSet.compl
  unfold areaSourceMeasure
  apply (Measure.ae_prod_iff_ae_ae hm).mpr
  by_cases h0 : n 0 = 0
  · have hnonzero : n 1 ≠ 0 ∨ n 2 ≠ 0 := by
      by_contra h
      push Not at h
      apply hn
      ext i
      fin_cases i <;> simp [h0, h.1, h.2]
    have hcoeff : ∀ᵐ theta : ℝ ∂volume, n 1 * Real.cos theta + n 2 * Real.sin theta ≠ 0 := by
      have ha : AnalyticOnNhd ℝ (fun theta => n 1 * Real.cos theta + n 2 * Real.sin theta)
          Set.univ := by
        intro theta _
        fun_prop
      rcases hnonzero with h1 | h2
      · exact analytic_ae_ne_zero _ ha 0 (by simpa using h1)
      · exact analytic_ae_ne_zero _ ha (Real.pi / 2) (by simpa using h2)
    filter_upwards [ae_restrict_of_ae hcoeff] with theta ht
    have hphi : ∀ᵐ phi : ℝ ∂volume,
        n 0 * Real.cos phi + (n 1 * Real.cos theta + n 2 * Real.sin theta) * Real.sin phi ≠ 0 := by
      refine analytic_ae_ne_zero _ (by intro phi _; fun_prop) (Real.pi / 2) ?_
      simpa using ht
    filter_upwards [ae_restrict_of_ae hphi] with phi hp
    simpa only [inner_sphereCoordinates] using hp
  · apply Filter.Eventually.of_forall
    intro theta
    have hphi : ∀ᵐ phi : ℝ ∂volume,
        n 0 * Real.cos phi + (n 1 * Real.cos theta + n 2 * Real.sin theta) * Real.sin phi ≠ 0 := by
      refine analytic_ae_ne_zero _ (by intro phi _; fun_prop) 0 ?_
      simpa using h0
    filter_upwards [ae_restrict_of_ae hphi] with phi hp
    simpa only [inner_sphereCoordinates] using hp

private lemma triangleBoundary_ae (T : SphericalTriangle) :
    ∀ᵐ p : ℝ × ℝ ∂areaSourceMeasure, sphereCoordinates p.2 p.1 ∉ triangleBoundary T := by
  obtain ⟨hn₁, hn₂, hn₃⟩ := SphericalTriangle.cross_ne_zero T
  filter_upwards [normal_boundary_ae _ hn₁, normal_boundary_ae _ hn₂,
    normal_boundary_ae _ hn₃] with p h₁ h₂ h₃
  intro hp
  rcases hp with hp | hp | hp
  · exact h₁ hp
  · exact h₂ hp
  · exact h₃ hp

private lemma antipodalRegion_measurableSet (region : Set V3) (hr : MeasurableSet region) :
    MeasurableSet (antipodalRegion region) :=
  continuous_neg.measurable hr

private theorem triangle_lune_area_decomposition (T : SphericalTriangle) :
    sphericalArea (geometricLune (cross T.z T.x) (cross T.x T.y)) +
    sphericalArea (geometricLune (cross T.x T.y) (cross T.y T.z)) +
    sphericalArea (geometricLune (cross T.y T.z) (cross T.z T.x)) =
      2 * Real.pi + 2 * sphericalArea (triangleRegion T) := by
  let a := geometricLune (cross T.z T.x) (cross T.x T.y)
  let b := geometricLune (cross T.x T.y) (cross T.y T.z)
  let c := geometricLune (cross T.y T.z) (cross T.z T.x)
  have ha : MeasurableSet a := geometricLune_measurableSet _ _
  have hb : MeasurableSet b := geometricLune_measurableSet _ _
  have hc : MeasurableSet c := geometricLune_measurableSet _ _
  have haa := antipodalRegion_measurableSet a ha
  have hba := antipodalRegion_measurableSet b hb
  have hca := antipodalRegion_measurableSet c hc
  have ht := triangleRegion_measurableSet T
  have hta := antipodalRegion_measurableSet _ ht
  have hs : MeasurableSet unitSphereSet :=
    (isClosed_eq continuous_norm continuous_const).measurableSet
  have hfun :
      (fun p => areaDensity a p + areaDensity b p + areaDensity c p +
        areaDensity (antipodalRegion a) p + areaDensity (antipodalRegion b) p +
        areaDensity (antipodalRegion c) p) =ᵐ[areaSourceMeasure]
      (fun p => areaDensity unitSphereSet p + 2 * areaDensity (triangleRegion T) p +
        2 * areaDensity (antipodalRegion (triangleRegion T)) p) := by
    filter_upwards [triangleBoundary_ae T] with p hp
    have h := congrArg (fun r : ℝ => r * Real.sin p.2)
      (triangle_lune_indicator_identity T (sphereCoordinates p.2 p.1) hp)
    simpa only [areaDensity, a, b, c, add_mul, mul_assoc, ite_mul, one_mul, zero_mul] using h
  have h₁ := areaDensity_integrable a ha
  have h₂ := areaDensity_integrable b hb
  have h₃ := areaDensity_integrable c hc
  have h₄ := areaDensity_integrable (antipodalRegion a) haa
  have h₅ := areaDensity_integrable (antipodalRegion b) hba
  have h₆ := areaDensity_integrable (antipodalRegion c) hca
  have hS := areaDensity_integrable unitSphereSet hs
  have hT := areaDensity_integrable (triangleRegion T) ht
  have hA := areaDensity_integrable (antipodalRegion (triangleRegion T)) hta
  have h12 := h₁.add h₂
  have h123 := h12.add h₃
  have h1234 := h123.add h₄
  have h12345 := h1234.add h₅
  simp only [Pi.add_def] at h12 h123 h1234 h12345
  have h2T := hT.const_mul 2
  have h2A := hA.const_mul 2
  have hST := hS.add h2T
  simp only [Pi.add_def] at hST
  have hint := integral_congr_ae hfun
  rw [integral_add h12345 h₆, integral_add h1234 h₅,
    integral_add h123 h₄, integral_add h12 h₃, integral_add h₁ h₂,
    integral_add hST h2A, integral_add hS h2T,
    integral_const_mul, integral_const_mul] at hint
  rw [← sphericalArea_eq_source_integral a ha, ← sphericalArea_eq_source_integral b hb,
    ← sphericalArea_eq_source_integral c hc,
    ← sphericalArea_eq_source_integral (antipodalRegion a) haa,
    ← sphericalArea_eq_source_integral (antipodalRegion b) hba,
    ← sphericalArea_eq_source_integral (antipodalRegion c) hca,
    ← sphericalArea_eq_source_integral unitSphereSet hs,
    ← sphericalArea_eq_source_integral (triangleRegion T) ht,
    ← sphericalArea_eq_source_integral (antipodalRegion (triangleRegion T)) hta,
    sphericalArea_antipodal, sphericalArea_antipodal, sphericalArea_antipodal,
    sphericalArea_antipodal, sphereRegion_area] at hint
  change sphericalArea a + sphericalArea b + sphericalArea c =
    2 * Real.pi + 2 * sphericalArea (triangleRegion T)
  linarith [hint]

private lemma hemisphere_pos_smul (r : ℝ) (n : V3) (hr : 0 < r) :
    hemisphere (r • n) = hemisphere n := by
  ext p
  simp only [hemisphere, Set.mem_ofPred_eq, real_inner_smul_right]
  constructor
  · rintro ⟨hp, h⟩
    refine ⟨hp, ?_⟩
    by_contra hn
    have := mul_neg_of_pos_of_neg hr (lt_of_not_ge hn)
    linarith
  · rintro ⟨hp, h⟩
    exact ⟨hp, mul_nonneg hr.le h⟩

private lemma hemisphere_normalize (n : V3) (hn : n ≠ 0) :
    hemisphere (NormedSpace.normalize n) = hemisphere n := by
  exact hemisphere_pos_smul _ n (inv_pos.mpr (norm_pos_iff.mpr hn))

private lemma hemisphere_isometry_image (f : V3 ≃ₗᵢ[ℝ] V3) (n : V3) :
    f '' hemisphere n = hemisphere (f n) := by
  ext p
  constructor
  · rintro ⟨q, hq, rfl⟩
    simpa only [hemisphere, Set.mem_ofPred_eq, f.norm_map, f.inner_map_map] using hq
  · intro hp
    refine ⟨f.symm p, ?_, f.apply_symm_apply p⟩
    have h : ‖f (f.symm p)‖ = 1 ∧ 0 ≤ ⟪f (f.symm p), f n⟫ := by
      simpa only [hemisphere, Set.mem_ofPred_eq, f.apply_symm_apply] using hp
    simpa only [hemisphere, Set.mem_ofPred_eq, f.norm_map, f.inner_map_map] using h

private lemma geometricLune_isometry_image (f : V3 ≃ₗᵢ[ℝ] V3) (n m : V3) :
    f '' geometricLune n m = geometricLune (f n) (f m) := by
  rw [geometricLune, Set.image_inter f.injective,
    hemisphere_isometry_image, hemisphere_isometry_image]
  rfl

private lemma pair_frame_triple (n m : V3) :
    ⟪n, cross m (cross n m)⟫ = ‖cross n m‖ ^ 2 := by
  rw [← EuclideanSpace.inner_cross_permutation (cross n m) n m, real_inner_self_eq_norm_sq]

private lemma pair_frame_independent (n m : V3) (hcross : cross n m ≠ 0) :
    LinearIndependent ℝ ![n, m, cross n m] := by
  apply EuclideanSpace.linearIndependent_of_inner_cross_ne_zero
  rw [pair_frame_triple]
  exact pow_ne_zero _ (norm_ne_zero_iff.mpr hcross)

private def pairFrameBasis (n m : V3) (hcross : cross n m ≠ 0) :
    Module.Basis (Fin 3) ℝ V3 :=
  basisOfLinearIndependentOfCardEqFinrank (pair_frame_independent n m hcross) (by simp)

private lemma pairFrameBasis_apply (n m : V3) (hcross : cross n m ≠ 0) (i : Fin 3) :
    pairFrameBasis n m hcross i = ![n, m, cross n m] i := by
  simp [pairFrameBasis, coe_basisOfLinearIndependentOfCardEqFinrank]

private theorem unit_pairs_matching_isometry (n m n' m' : V3)
    (hn : ‖n‖ = 1) (hm : ‖m‖ = 1) (hn' : ‖n'‖ = 1) (hm' : ‖m'‖ = 1)
    (hinner : ⟪n, m⟫ = ⟪n', m'⟫) (hcross : cross n m ≠ 0) :
    ∃ f : V3 ≃ₗᵢ[ℝ] V3, f n = n' ∧ f m = m' := by
  have hreverse : ⟪m, n⟫ = ⟪m', n'⟫ :=
    (real_inner_comm _ _).trans (hinner.trans (real_inner_comm _ _))
  have hdiag : ⟪cross n m, cross n m⟫ = ⟪cross n' m', cross n' m'⟫ := by
    rw [EuclideanSpace.inner_cross_cross, EuclideanSpace.inner_cross_cross]
    simp only [real_inner_self_eq_norm_sq, hn, hm, hn', hm', hinner, hreverse]
  have hnormCross : ‖cross n m‖ = ‖cross n' m'‖ := by
    apply (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp
    simpa only [real_inner_self_eq_norm_sq] using hdiag
  have hcross' : cross n' m' ≠ 0 := by
    intro hz
    have hzero : ⟪cross n m, cross n m⟫ = 0 := by simpa only [hz, inner_zero_left] using hdiag
    exact hcross (inner_self_eq_zero.mp hzero)
  have hnc : ⟪cross n m, n⟫ = 0 := (real_inner_comm _ _).trans (EuclideanSpace.inner_self_cross n m)
  have hmc : ⟪cross n m, m⟫ = 0 := (real_inner_comm _ _).trans (EuclideanSpace.inner_cross_self n m)
  have hnc' : ⟪cross n' m',
      n'⟫ = 0 := (real_inner_comm _ _).trans (EuclideanSpace.inner_self_cross n' m')
  have hmc' : ⟪cross n' m',
      m'⟫ = 0 := (real_inner_comm _ _).trans (EuclideanSpace.inner_cross_self n' m')
  obtain ⟨f, hf⟩ := Module.Basis.exists_linearIsometryEquiv_of_inner_eq
    (pairFrameBasis n m hcross) (pairFrameBasis n' m' hcross') (by
      intro i j
      simp only [pairFrameBasis_apply]
      fin_cases i <;> fin_cases j <;>
        simp [hn, hm, hn', hm', hinner, hreverse,
          EuclideanSpace.inner_self_cross, EuclideanSpace.inner_cross_self, hnc, hmc, hnc', hmc',
          hnormCross])
  exact ⟨f, by simpa [pairFrameBasis_apply] using hf 0,
    by simpa [pairFrameBasis_apply] using hf 1⟩

private lemma angle_mem_Ioo_of_cross_ne_zero (n m : V3) (hcross : cross n m ≠ 0) :
    angle n m ∈ Set.Ioo (0 : ℝ) Real.pi := by
  have hpositive := norm_pos_iff.mpr hcross
  rw [EuclideanSpace.norm_cross] at hpositive
  have hnonneg := mul_nonneg (norm_nonneg n) (norm_nonneg m)
  have hsin : 0 < Real.sin (angle n m) :=
    ((mul_pos_iff.mp hpositive).resolve_right (by rintro ⟨h, _⟩; linarith)).2
  constructor
  · by_contra h
    have hz : angle n m = 0 := le_antisymm (not_lt.mp h) (angle_nonneg n m)
    rw [hz, Real.sin_zero] at hsin
    linarith
  · by_contra h
    have hz : angle n m = Real.pi := le_antisymm (angle_le_pi n m) (not_lt.mp h)
    rw [hz, Real.sin_pi] at hsin
    linarith

private lemma geometricLuneAngle_mem_Ioo (n m : V3) (hcross : cross n m ≠ 0) :
    geometricLuneAngle n m ∈ Set.Ioo (0 : ℝ) Real.pi := by
  obtain ⟨hl, hu⟩ := angle_mem_Ioo_of_cross_ne_zero n m hcross
  simp only [geometricLuneAngle, Set.mem_Ioo]
  constructor <;> linarith

private theorem geometricLune_standard_isometry (n m : V3) (hcross : cross n m ≠ 0) :
    ∃ f : V3 ≃ₗᵢ[ℝ] V3,
      f '' geometricLune n m = standardLune (geometricLuneAngle n m) := by
  have hn : n ≠ 0 := by rintro rfl; simp [cross] at hcross
  have hm : m ≠ 0 := by rintro rfl; simp [cross] at hcross
  let nn := NormedSpace.normalize n
  let mm := NormedSpace.normalize m
  let alpha := geometricLuneAngle n m
  have hnn : ‖nn‖ = 1 := NormedSpace.norm_normalize hn
  have hmm : ‖mm‖ = 1 := NormedSpace.norm_normalize hm
  have hnormalized : cross nn mm ≠ 0 := by
    have heq : cross nn mm = (‖n‖⁻¹ * ‖m‖⁻¹) • cross n m := by
      change cross (‖n‖⁻¹ • n) (‖m‖⁻¹ • m) = (‖n‖⁻¹ * ‖m‖⁻¹) • cross n m
      rw [LinearMap.map_smul₂, map_smul, smul_smul]
    rw [heq]
    exact smul_ne_zero (mul_ne_zero (inv_ne_zero (norm_ne_zero_iff.mpr hn))
      (inv_ne_zero (norm_ne_zero_iff.mpr hm))) hcross
  have hfirst : ‖(!₂[0, 0, 1] : V3)‖ = 1 := by
    apply (sq_eq_sq₀ (norm_nonneg _) (by norm_num : (0 : ℝ) ≤ 1)).mp
    norm_num [norm_toLp_three_sq]
  have hsecond : ‖(!₂[0, Real.sin alpha, -Real.cos alpha] : V3)‖ = 1 := by
    apply (sq_eq_sq₀ (norm_nonneg _) (by norm_num : (0 : ℝ) ≤ 1)).mp
    rw [norm_toLp_three_sq]
    nlinarith [Real.sin_sq_add_cos_sq alpha]
  have hg : ⟪nn, mm⟫ = ⟪(!₂[0, 0, 1] : V3), !₂[0, Real.sin alpha, -Real.cos alpha]⟫ := by
    rw [inner_eq_cos_angle_of_norm_eq_one hnn hmm, inner_toLp_three]
    simp only [nn, mm, angle_normalize_left, angle_normalize_right, zero_mul,
      zero_add, one_mul, alpha, geometricLuneAngle, Real.cos_pi_sub, neg_neg]
  obtain ⟨f, hfn, hfm⟩ := unit_pairs_matching_isometry nn mm _ _
    hnn hmm hfirst hsecond hg hnormalized
  have hlune : geometricLune nn mm = geometricLune n m := by
    simp only [geometricLune, nn, mm, hemisphere_normalize n hn, hemisphere_normalize m hm]
  refine ⟨f, ?_⟩
  rw [← hlune]
  simpa only [standardLune, hfn, hfm, alpha] using geometricLune_isometry_image f nn mm

private lemma isometry_normalize (f : V3 ≃ₗᵢ[ℝ] V3) (v : V3) :
    f (NormedSpace.normalize v) = NormedSpace.normalize (f v) := by
  simp [NormedSpace.normalize, f.norm_map]

private lemma normalize_measurable : Measurable (NormedSpace.normalize : V3 → V3) := by
  unfold NormedSpace.normalize
  fun_prop

private def truncatedCone (region : Set V3) : Set V3 :=
  {v | 0 < ‖v‖ ∧ ‖v‖ ≤ 1 ∧ NormedSpace.normalize v ∈ region}

private lemma truncatedCone_measurableSet (region : Set V3) (hr : MeasurableSet region) :
    MeasurableSet (truncatedCone region) := by
  have e : truncatedCone region =
      {v | 0 < ‖v‖} ∩ ({v | ‖v‖ ≤ 1} ∩ NormedSpace.normalize ⁻¹' region) := by
    ext v
    simp [truncatedCone]
  rw [e]
  exact (measurableSet_lt measurable_const measurable_norm).inter
    ((measurableSet_le measurable_norm measurable_const).inter (normalize_measurable hr))

private lemma truncatedCone_radial_membership (region : Set V3) (p : V3) (hp : ‖p‖ = 1)
    (r : ℝ) (hr : 0 < r) :
    r • p ∈ truncatedCone region ↔ r ≤ 1 ∧ p ∈ region := by
  simp only [truncatedCone, Set.mem_ofPred_eq, norm_smul, Real.norm_eq_abs,
    abs_of_pos hr, hp, mul_one, normalize_smul_of_pos_of_norm_eq_one r p hr hp, hr, true_and]

private lemma truncatedCone_isometry_image (f : V3 ≃ₗᵢ[ℝ] V3) (region : Set V3) :
    f '' truncatedCone region = truncatedCone (f '' region) := by
  ext p
  constructor
  · rintro ⟨q, ⟨hq0, hq1, hqR⟩, rfl⟩
    refine ⟨by simpa only [f.norm_map] using hq0,
      by simpa only [f.norm_map] using hq1, ?_⟩
    exact ⟨NormedSpace.normalize q, hqR, isometry_normalize f q⟩
  · rintro ⟨hp0, hp1, q, hq, heq⟩
    refine ⟨f.symm p, ⟨by simpa only [f.symm.norm_map] using hp0,
      by simpa only [f.symm.norm_map] using hp1, ?_⟩, f.apply_symm_apply p⟩
    rw [← isometry_normalize f.symm p, ← heq, f.symm_apply_apply]
    exact hq

private theorem truncatedCone_volume_isometry (f : V3 ≃ₗᵢ[ℝ] V3) (region : Set V3)
    (hr : MeasurableSet region) :
    (volume : Measure V3) (truncatedCone (f '' region)) = volume (truncatedCone region) := by
  rw [← truncatedCone_isometry_image f region]
  have heq : f '' truncatedCone region = f.symm ⁻¹' truncatedCone region := by
    ext p
    constructor
    · rintro ⟨q, hq, rfl⟩
      simpa only [Set.mem_preimage, f.symm_apply_apply] using hq
    · intro hp
      exact ⟨f.symm p, hp, f.apply_symm_apply p⟩
  rw [heq]
  exact f.symm.measurePreserving.measure_preimage (truncatedCone_measurableSet region
      hr).nullMeasurableSet

private def tripleCoordinatesEquiv : V3 ≃ᵐ (ℝ × (ℝ × ℝ)) :=
  ((MeasurableEquiv.toLp 2 (Fin 3 → ℝ)).symm.trans
    (MeasurableEquiv.piFinSuccAbove (fun _ : Fin 3 => ℝ) 0)).trans
    (MeasurableEquiv.prodCongr (MeasurableEquiv.refl ℝ)
      (MeasurableEquiv.finTwoArrow : (Fin 2 → ℝ) ≃ᵐ (ℝ × ℝ)))

private lemma tripleCoordinatesEquiv_symm_apply (x y z : ℝ) :
    tripleCoordinatesEquiv.symm (x, (y, z)) = (!₂[x, y, z] : V3) := by
  apply WithLp.ofLp_injective
  ext i
  fin_cases i <;> rfl

private lemma tripleCoordinatesEquiv_measurePreserving :
    MeasurePreserving tripleCoordinatesEquiv (volume : Measure V3) volume := by
  exact ((PiLp.volume_preserving_ofLp (Fin 3)).trans
    (volume_preserving_piFinSuccAbove (fun _ : Fin 3 => ℝ) 0)).trans
    ((MeasurePreserving.id (volume : Measure ℝ)).prod (volume_preserving_finTwoArrow ℝ))

private def cylindricalCoordinates (x : ℝ) (p : ℝ × ℝ) : V3 :=
  !₂[x, p.1 * Real.cos p.2, p.1 * Real.sin p.2]

private theorem cylindricalCoordinates_lintegral (f : V3 → ℝ≥0∞) (hf : Measurable f) :
    (∫⁻ v : V3, f v) =
      ∫⁻ x : ℝ, ∫⁻ r in Set.Ioi (0 : ℝ), ∫⁻ theta in Set.Ioo (-Real.pi) Real.pi,
        ENNReal.ofReal r * f (cylindricalCoordinates x (r, theta)) := by
  have hp := MeasurePreserving.symm tripleCoordinatesEquiv tripleCoordinatesEquiv_measurePreserving
  calc
    _ = ∫⁻ p : ℝ × (ℝ × ℝ), f (tripleCoordinatesEquiv.symm p) :=
      (hp.lintegral_comp_emb tripleCoordinatesEquiv.symm.measurableEmbedding f).symm
    _ = ∫⁻ x : ℝ, ∫⁻ q : ℝ × ℝ, f (tripleCoordinatesEquiv.symm (x, q)) :=
      lintegral_prod _ (hf.comp tripleCoordinatesEquiv.symm.measurable).aemeasurable
    _ = ∫⁻ x : ℝ, ∫⁻ p in polarCoord.target,
        ENNReal.ofReal p.1 * f (cylindricalCoordinates x p) := by
      apply lintegral_congr
      intro x
      simpa only [smul_eq_mul, polarCoord_symm_apply,
        tripleCoordinatesEquiv_symm_apply, cylindricalCoordinates] using
        (lintegral_comp_polarCoord_symm (fun q => f (tripleCoordinatesEquiv.symm (x, q)))).symm
    _ = _ := by
      apply lintegral_congr
      intro x
      rw [polarCoord_target]
      apply setLIntegral_prod
      have hm : Measurable (fun p : ℝ × ℝ => ENNReal.ofReal p.1 * f (cylindricalCoordinates x p))
          := by
        unfold cylindricalCoordinates
        fun_prop
      exact hm.aemeasurable

private theorem cylindricalCoordinates_lintegral_angles_first (f : V3 → ℝ≥0∞) (hf : Measurable f) :
    (∫⁻ v : V3, f v) =
      ∫⁻ theta in Set.Ioo (-Real.pi) Real.pi, ∫⁻ x : ℝ, ∫⁻ r in Set.Ioi (0 : ℝ),
        ENNReal.ofReal r * f (cylindricalCoordinates x (r, theta)) := by
  rw [cylindricalCoordinates_lintegral f hf]
  calc
    _ = ∫⁻ x : ℝ, ∫⁻ theta in Set.Ioo (-Real.pi) Real.pi, ∫⁻ r in Set.Ioi (0 : ℝ),
        ENNReal.ofReal r * f (cylindricalCoordinates x (r, theta)) := by
      apply lintegral_congr
      intro x
      apply lintegral_lintegral_swap
      have hm : Measurable (fun p : ℝ × ℝ => ENNReal.ofReal p.1 * f (cylindricalCoordinates x
          (p.1, p.2))) := by
        unfold cylindricalCoordinates
        fun_prop
      exact hm.aemeasurable
    _ = _ := by
      apply lintegral_lintegral_swap
      have hm : Measurable (fun p : (ℝ × ℝ) × ℝ =>
          ENNReal.ofReal p.2 * f (cylindricalCoordinates p.1.1 (p.2, p.1.2))) := by
        unfold cylindricalCoordinates
        fun_prop
      exact (hm.lintegral_prod_right' (ν := volume.restrict (Set.Ioi (0 : ℝ)))).aemeasurable

private lemma cylindricalCoordinates_radial (r phi theta : ℝ) :
    cylindricalCoordinates (r * Real.cos phi) (r * Real.sin phi, theta) =
      r • sphereCoordinates phi theta := by
  apply WithLp.ofLp_injective
  ext i
  fin_cases i <;> simp [cylindricalCoordinates, sphereCoordinates, mul_assoc]

private theorem height_radius_polar_lintegral (f : V3 → ℝ≥0∞) (hf : Measurable f) (theta : ℝ) :
    (∫⁻ x : ℝ, ∫⁻ r in Set.Ioi (0 : ℝ),
        ENNReal.ofReal r * f (cylindricalCoordinates x (r, theta))) =
      ∫⁻ rho in Set.Ioi (0 : ℝ), ∫⁻ phi in Set.Ioo (-Real.pi) Real.pi,
        ENNReal.ofReal rho * ENNReal.ofReal (rho * Real.sin phi) *
          f (rho • sphereCoordinates phi theta) := by
  let g : ℝ × ℝ → ℝ≥0∞ := fun p => ENNReal.ofReal p.2 * f (cylindricalCoordinates p.1 (p.2, theta))
  have hg : Measurable g := by
    unfold g cylindricalCoordinates
    fun_prop
  calc
    _ = ∫⁻ x : ℝ, ∫⁻ r : ℝ, g (x, r) := by
      apply lintegral_congr
      intro x
      rw [← lintegral_indicator measurableSet_Ioi]
      apply lintegral_congr
      intro r
      by_cases hr : 0 < r
      · simp [hr, g]
      · simp [hr, g, ENNReal.ofReal_eq_zero.mpr (not_lt.mp hr)]
    _ = ∫⁻ p : ℝ × ℝ, g p := (lintegral_prod g hg.aemeasurable).symm
    _ = ∫⁻ p in polarCoord.target, ENNReal.ofReal p.1 * g (polarCoord.symm p) := by
      simpa only [smul_eq_mul] using (lintegral_comp_polarCoord_symm g).symm
    _ = ∫⁻ rho in Set.Ioi (0 : ℝ), ∫⁻ phi in Set.Ioo (-Real.pi) Real.pi,
        ENNReal.ofReal rho * ENNReal.ofReal (rho * Real.sin phi) *
          f (cylindricalCoordinates (rho * Real.cos phi) (rho * Real.sin phi, theta)) := by
      rw [polarCoord_target]
      simp only [g, polarCoord_symm_apply, mul_assoc]
      apply setLIntegral_prod
      have hm : Measurable (fun p : ℝ × ℝ => ENNReal.ofReal p.1 *
          (ENNReal.ofReal (p.1 * Real.sin p.2) *
            f (cylindricalCoordinates (p.1 * Real.cos p.2) (p.1 * Real.sin p.2, theta)))) := by
        unfold cylindricalCoordinates
        fun_prop
      exact hm.aemeasurable
    _ = _ := by simp only [cylindricalCoordinates_radial]

private theorem sphericalCoordinates_lintegral (f : V3 → ℝ≥0∞) (hf : Measurable f) :
    (∫⁻ v : V3, f v) =
      ∫⁻ theta in Set.Ioo (-Real.pi) Real.pi, ∫⁻ rho in Set.Ioi (0 : ℝ),
        ∫⁻ phi in Set.Ioo (0 : ℝ) Real.pi,
          ENNReal.ofReal (rho ^ 2 * Real.sin phi) * f (rho • sphereCoordinates phi theta) := by
  rw [cylindricalCoordinates_lintegral_angles_first f hf]
  apply lintegral_congr
  intro theta
  rw [height_radius_polar_lintegral f hf theta]
  apply setLIntegral_congr_fun measurableSet_Ioi
  intro rho hrho
  have hsubset : Set.Ioo (0 : ℝ) Real.pi ⊆ Set.Ioo (-Real.pi) Real.pi := by
    intro phi hp
    exact ⟨by linarith [hp.1, Real.pi_pos], hp.2⟩
  let g : ℝ → ℝ≥0∞ := fun phi => ENNReal.ofReal rho * ENNReal.ofReal (rho * Real.sin phi) *
    f (rho • sphereCoordinates phi theta)
  calc
    _ = ∫⁻ phi in Set.Ioo (-Real.pi) Real.pi,
        (Set.Ioo (0 : ℝ) Real.pi).indicator g phi := by
      apply setLIntegral_congr_fun measurableSet_Ioo
      intro phi hphi
      by_cases hp : phi ∈ Set.Ioo (0 : ℝ) Real.pi
      · simp only [Set.indicator_of_mem hp, g]
      · have hphi0 : phi ≤ 0 := by
          by_contra h
          exact hp ⟨lt_of_not_ge h, hphi.2⟩
        have hsin : Real.sin phi ≤ 0 := by
          rcases hphi0.lt_or_eq with h | rfl
          · exact (Real.sin_neg_of_neg_of_neg_pi_lt h hphi.1).le
          · norm_num
        have hz : ENNReal.ofReal (rho * Real.sin phi) = 0 :=
          ENNReal.ofReal_eq_zero.mpr (mul_nonpos_of_nonneg_of_nonpos hrho.le hsin)
        simp only [Set.indicator_of_notMem hp, g, hz, mul_zero, zero_mul]
    _ = ∫⁻ phi in Set.Ioo (0 : ℝ) Real.pi, g phi := by
      rw [lintegral_indicator measurableSet_Ioo]
      rw [Measure.restrict_restrict measurableSet_Ioo, Set.inter_eq_left.mpr hsubset]
    _ = _ := by
      apply setLIntegral_congr_fun measurableSet_Ioo
      intro phi _
      dsimp only [g]
      rw [← ENNReal.ofReal_mul hrho.le]
      congr 2
      ring

private lemma openInterval_ae_halfOpen (a b : ℝ) :
    Set.Ioo a b =ᵐ[(volume : Measure ℝ)] Set.Ioc a b := by
  have hne : ∀ᵐ x : ℝ ∂volume, x ≠ b := by rw [ae_iff]; simp
  filter_upwards [hne] with x hx
  simp only [Set.mem_Ioo, Set.mem_Ioc]
  constructor
  · rintro ⟨ha, hb⟩
    exact ⟨ha, hb.le⟩
  · rintro ⟨ha, hb⟩
    exact ⟨ha, lt_of_le_of_ne hb hx⟩

open Classical in
private theorem sphericalArea_lintegral_longitude (region : Set V3) (hr : MeasurableSet region)
    (t : ℝ) :
    (∫⁻ theta in Set.Ioo t (t + 2 * Real.pi), ∫⁻ phi in Set.Ioo (0 : ℝ) Real.pi,
      ENNReal.ofReal (areaDensity region (theta, phi))) =
      ENNReal.ofReal (sphericalArea region) := by
  let mu : Measure (ℝ × ℝ) :=
    (volume.restrict (Set.Ioc t (t + 2 * Real.pi))).prod
      (volume.restrict (Set.Ioc (0 : ℝ) Real.pi))
  have hi : Integrable (areaDensity region) mu := areaDensity_integrable_window region hr t
  have hnonneg : 0 ≤ᵐ[mu] areaDensity region := by
    dsimp only [mu]
    apply (Measure.ae_prod_iff_ae_ae
      (measurableSet_le measurable_const (areaDensity_measurable region hr))).mpr
    apply Filter.Eventually.of_forall
    intro theta
    filter_upwards [ae_restrict_mem measurableSet_Ioc] with phi hp
    unfold areaDensity
    split_ifs
    · exact Real.sin_nonneg_of_nonneg_of_le_pi hp.1.le hp.2
    · exact le_refl 0
  have hlin := ofReal_integral_eq_lintegral_ofReal hi hnonneg
  calc
    _ = ∫⁻ theta in Set.Ioc t (t + 2 * Real.pi), ∫⁻ phi in Set.Ioc (0 : ℝ) Real.pi,
        ENNReal.ofReal (areaDensity region (theta, phi)) := by
      rw [setLIntegral_congr (openInterval_ae_halfOpen t (t + 2 * Real.pi))]
      apply lintegral_congr
      intro theta
      exact setLIntegral_congr (openInterval_ae_halfOpen 0 Real.pi)
    _ = ∫⁻ p, ENNReal.ofReal (areaDensity region p) ∂mu :=
      (lintegral_prod _
        (ENNReal.measurable_ofReal.comp (areaDensity_measurable region hr)).aemeasurable).symm
    _ = _ := by rw [← hlin, sphericalArea_eq_window_integral region hr t]

private lemma radial_square_lintegral :
    (∫⁻ r in Set.Ioi (0 : ℝ), if r ≤ 1 then ENNReal.ofReal (r ^ 2) else 0) =
      ENNReal.ofReal ((1 : ℝ) / 3) := by
  have hi : Integrable (fun r : ℝ => r ^ 2) (volume.restrict (Set.Ioc (0 : ℝ) 1)) :=
    (show ContinuousOn (fun r : ℝ => r ^ 2) (Set.uIcc (0 : ℝ) 1) from by
        fun_prop).intervalIntegrable.1
  have hnonneg : 0 ≤ᵐ[volume.restrict (Set.Ioc (0 : ℝ) 1)] (fun r : ℝ => r ^ 2) :=
    Filter.Eventually.of_forall sq_nonneg
  have hlin := ofReal_integral_eq_lintegral_ofReal hi hnonneg
  calc
    _ = ∫⁻ r in Set.Ioc (0 : ℝ) 1, ENNReal.ofReal (r ^ 2) := by
      change (∫⁻ r in Set.Ioi (0 : ℝ),
        (Set.Iic (1 : ℝ)).indicator (fun r => ENNReal.ofReal (r ^ 2)) r) = _
      rw [lintegral_indicator measurableSet_Iic, Measure.restrict_restrict measurableSet_Iic]
      have hset : Set.Iic (1 : ℝ) ∩ Set.Ioi (0 : ℝ) = Set.Ioc (0 : ℝ) 1 := by
        ext r
        constructor <;> rintro ⟨ha, hb⟩ <;> exact ⟨hb, ha⟩
      rw [hset]
    _ = _ := by
      rw [← hlin, ← intervalIntegral.integral_of_le (by norm_num : (0 : ℝ) ≤ 1)]
      norm_num

open Classical in
private def coneIndicator (region : Set V3) (v : V3) : ℝ≥0∞ :=
  if v ∈ truncatedCone region then 1 else 0

open Classical in
private lemma coneIndicator_measurable (region : Set V3) (hr : MeasurableSet region) :
    Measurable (coneIndicator region) :=
  Measurable.ite (truncatedCone_measurableSet region hr) measurable_const measurable_const

open Classical in
private lemma truncatedCone_volume_eq_lintegral (region : Set V3) (hr : MeasurableSet region) :
    (volume : Measure V3) (truncatedCone region) = ∫⁻ v, coneIndicator region v := by
  rw [show coneIndicator region = (truncatedCone region).indicator (fun _ => (1 : ℝ≥0∞)) by
    funext v; simp only [coneIndicator, Set.indicator_apply]]
  rw [lintegral_indicator (truncatedCone_measurableSet region hr)]
  simp

private lemma sphericalArea_nonneg (region : Set V3) : 0 ≤ sphericalArea region := by
  unfold sphericalArea
  apply intervalIntegral.integral_nonneg (by positivity : (0 : ℝ) ≤ 2 * Real.pi)
  intro theta _
  apply intervalIntegral.integral_nonneg Real.pi_pos.le
  intro phi hp
  split_ifs
  · exact Real.sin_nonneg_of_nonneg_of_le_pi (by linarith [hp.1]) (by linarith [hp.2])
  · exact le_refl 0

private theorem truncatedCone_volume_eq_coordinateArea (region : Set V3) (hr : MeasurableSet
    region) :
    (volume : Measure V3) (truncatedCone region) =
      ENNReal.ofReal ((1 : ℝ) / 3) * ENNReal.ofReal (sphericalArea region) := by
  rw [truncatedCone_volume_eq_lintegral region hr,
    sphericalCoordinates_lintegral (coneIndicator region) (coneIndicator_measurable region hr)]
  have hrad : Measurable (fun rho : ℝ => if rho ≤ 1 then ENNReal.ofReal (rho ^ 2) else 0) :=
    Measurable.ite measurableSet_Iic (by fun_prop) measurable_const
  have hinner (theta phi : ℝ) :
      (∫⁻ rho in Set.Ioi (0 : ℝ),
        ENNReal.ofReal (rho ^ 2 * Real.sin phi) *
          coneIndicator region (rho • sphereCoordinates phi theta)) =
      ENNReal.ofReal ((1 : ℝ) / 3) * ENNReal.ofReal (areaDensity region (theta, phi)) := by
    calc
      _ = ∫⁻ rho in Set.Ioi (0 : ℝ),
          (if rho ≤ 1 then ENNReal.ofReal (rho ^ 2) else 0) *
            ENNReal.ofReal (areaDensity region (theta, phi)) := by
        apply setLIntegral_congr_fun measurableSet_Ioi
        intro rho hrho
        dsimp only
        rw [ENNReal.ofReal_mul (sq_nonneg rho), coneIndicator,
          truncatedCone_radial_membership region _ (sphereCoordinates_unit phi theta) rho hrho]
        unfold areaDensity
        by_cases h1 : rho ≤ 1 <;> by_cases h2 : sphereCoordinates phi theta ∈ region <;>
          simp [h1, h2]
      _ = _ := by rw [lintegral_mul_const _ hrad, radial_square_lintegral]
  calc
    _ = ∫⁻ theta in Set.Ioo (-Real.pi) Real.pi, ∫⁻ phi in Set.Ioo (0 : ℝ) Real.pi,
        ∫⁻ rho in Set.Ioi (0 : ℝ),
          ENNReal.ofReal (rho ^ 2 * Real.sin phi) *
            coneIndicator region (rho • sphereCoordinates phi theta) := by
      apply lintegral_congr
      intro theta
      apply lintegral_lintegral_swap
      have hc := coneIndicator_measurable region hr
      have hm : Measurable (fun p : ℝ × ℝ => ENNReal.ofReal (p.1 ^ 2 * Real.sin p.2) *
          coneIndicator region (p.1 • sphereCoordinates p.2 theta)) := by
        unfold sphereCoordinates
        fun_prop
      exact hm.aemeasurable
    _ = ∫⁻ theta in Set.Ioo (-Real.pi) Real.pi, ∫⁻ phi in Set.Ioo (0 : ℝ) Real.pi,
        ENNReal.ofReal ((1 : ℝ) / 3) * ENNReal.ofReal (areaDensity region (theta, phi)) := by
      apply lintegral_congr
      intro theta
      apply lintegral_congr
      intro phi
      exact hinner theta phi
    _ = ENNReal.ofReal ((1 : ℝ) / 3) *
        (∫⁻ theta in Set.Ioo (-Real.pi) Real.pi, ∫⁻ phi in Set.Ioo (0 : ℝ) Real.pi,
          ENNReal.ofReal (areaDensity region (theta, phi))) := by
      simp only [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
    _ = _ := by
      have h := sphericalArea_lintegral_longitude region hr (-Real.pi)
      rw [show -Real.pi + 2 * Real.pi = Real.pi by ring] at h
      rw [h]

private theorem coordinateArea_coneVolume (region : Set V3) (hr : MeasurableSet region) :
    sphericalArea region = 3 * ((volume : Measure V3) (truncatedCone region)).toReal := by
  have h := congrArg ENNReal.toReal (truncatedCone_volume_eq_coordinateArea region hr)
  rw [ENNReal.toReal_mul, ENNReal.toReal_ofReal (by norm_num : (0 : ℝ) ≤ 1 / 3),
    ENNReal.toReal_ofReal (sphericalArea_nonneg region)] at h
  linarith

private theorem sphericalArea_isometry (f : V3 ≃ₗᵢ[ℝ] V3) (region : Set V3)
    (hr : MeasurableSet region) : sphericalArea (f '' region) = sphericalArea region := by
  have himage : MeasurableSet (f '' region) :=
    f.toMeasurableEquiv.measurableEmbedding.measurableSet_image' hr
  rw [coordinateArea_coneVolume _ himage, coordinateArea_coneVolume region hr,
    truncatedCone_volume_isometry f region hr]

private theorem geometricLune_area (n m : V3) (hcross : cross n m ≠ 0) :
    sphericalArea (geometricLune n m) = 2 * geometricLuneAngle n m := by
  obtain ⟨f, hf⟩ := geometricLune_standard_isometry n m hcross
  calc
    _ = sphericalArea (f '' geometricLune n m) :=
      (sphericalArea_isometry f _ (geometricLune_measurableSet n m)).symm
    _ = sphericalArea (standardLune (geometricLuneAngle n m)) := by rw [hf]
    _ = _ := standardLune_area _ (geometricLuneAngle_mem_Ioo n m hcross)

private theorem sphericalArea_triangleRegion (T : SphericalTriangle) :
    sphericalArea (triangleRegion T) = T.alpha + T.beta + T.gamma - Real.pi := by
  have hx : T.x ≠ 0 := norm_ne_zero_iff.mp (by rw [T.norm_x]; norm_num)
  have hy : T.y ≠ 0 := norm_ne_zero_iff.mp (by rw [T.norm_y]; norm_num)
  have hz : T.z ≠ 0 := norm_ne_zero_iff.mp (by rw [T.norm_z]; norm_num)
  have hα : cross (cross T.z T.x) (cross T.x T.y) ≠ 0 := by
    rw [EuclideanSpace.cross_cross_cross_eq_inner_smul]
    exact smul_ne_zero (ne_of_gt T.positive) hx
  have hβ : cross (cross T.x T.y) (cross T.y T.z) ≠ 0 := by
    rw [EuclideanSpace.cross_cross_cross_eq_inner_smul]
    exact smul_ne_zero (ne_of_gt T.cycle.positive) hy
  have hγ : cross (cross T.y T.z) (cross T.z T.x) ≠ 0 := by
    rw [EuclideanSpace.cross_cross_cross_eq_inner_smul]
    exact smul_ne_zero (ne_of_gt T.cycle.cycle.positive) hz
  have h := triangle_lune_area_decomposition T
  rw [geometricLune_area _ _ hα, geometricLune_area _ _ hβ, geometricLune_area _ _ hγ,
    (triangle_lune_angles T).1, (triangle_lune_angles T).2.1, (triangle_lune_angles T).2.2] at h
  linarith

/-! ### Area on the sphere -/

private lemma smul_image_ae_eq_truncatedCone {s : Set (sphere (0 : V3) 1)} :
    (volume : Measure V3) (Set.Ioo (0 : ℝ) 1 • ((↑) '' s)) =
      volume (truncatedCone ((↑) '' s)) := by
  apply le_antisymm
  · apply measure_mono
    rintro v ⟨r, hr, _, ⟨p, hp, rfl⟩, rfl⟩
    have hpn : ‖(p : V3)‖ = 1 := norm_eq_of_mem_sphere p
    exact (truncatedCone_radial_membership _ _ hpn r hr.1).2 ⟨hr.2.le, p, hp, rfl⟩
  · calc (volume : Measure V3) (truncatedCone ((↑) '' s))
        ≤ (volume : Measure V3) ((Set.Ioo (0 : ℝ) 1 • ((↑) '' s)) ∪ sphere (0 : V3) 1) := by
          apply measure_mono
          intro v hv
          obtain ⟨h0, h1, hn⟩ := hv
          rcases h1.lt_or_eq with h1 | h1
          · left
            refine ⟨‖v‖, ⟨h0, h1⟩, NormedSpace.normalize v, hn, ?_⟩
            exact NormedSpace.norm_smul_normalize v
          · right
            simpa using h1
      _ ≤ (volume : Measure V3) (Set.Ioo (0 : ℝ) 1 • ((↑) '' s)) +
            (volume : Measure V3) (sphere (0 : V3) 1) :=
          measure_union_le _ _
      _ = (volume : Measure V3) (Set.Ioo (0 : ℝ) 1 • ((↑) '' s)) := by
          rw [Measure.addHaar_sphere, add_zero]

private lemma toSphere_eq_ofReal_sphericalArea {s : Set (sphere (0 : V3) 1)}
    (hs : MeasurableSet s) :
    (volume : Measure V3).toSphere s = ENNReal.ofReal (sphericalArea ((↑) '' s)) := by
  have hm : MeasurableSet ((↑) '' s : Set V3) :=
    (MeasurableEmbedding.subtype_coe isClosed_sphere.measurableSet).measurableSet_image' hs
  rw [Measure.toSphere_apply' _ hs, smul_image_ae_eq_truncatedCone,
    truncatedCone_volume_eq_coordinateArea _ hm, finrank_euclideanSpace_fin, ← mul_assoc,
    ← ENNReal.ofReal_natCast, ← ENNReal.ofReal_mul (by norm_num)]
  norm_num

private lemma image_coe_setOf {P : V3 → Prop} :
    ((↑) '' {p : sphere (0 : V3) 1 | P (p : V3)} : Set V3) = {v | ‖v‖ = 1 ∧ P v} := by
  ext v
  constructor
  · rintro ⟨p, hp, rfl⟩
    exact ⟨norm_eq_of_mem_sphere p, hp⟩
  · rintro ⟨hv, hp⟩
    exact ⟨⟨v, by simpa using hv⟩, hp, rfl⟩

/-- **Area of a lune.** For non-parallel `n m : EuclideanSpace ℝ (Fin 3)` (that is, `n × m ≠ 0`),
the lune `{p | 0 ≤ ⟪p, n⟫ ∧ 0 ≤ ⟪p, m⟫}` on the unit sphere has area `2 (π - angle n m)` for the
measure `Measure.toSphere` of the Lebesgue measure. -/
theorem toSphere_lune {n m : V3} (h : cross n m ≠ 0) :
    (volume : Measure V3).toSphere {p : sphere (0 : V3) 1 | 0 ≤ ⟪(p : V3), n⟫ ∧ 0 ≤ ⟪(p : V3), m⟫} =
      ENNReal.ofReal (2 * (Real.pi - angle n m)) := by
  have hs : MeasurableSet {p : sphere (0 : V3) 1 | 0 ≤ ⟪(p : V3), n⟫ ∧ 0 ≤ ⟪(p : V3), m⟫} := by
    rw [Set.ofPred_and]
    exact ((isClosed_le continuous_const (continuous_subtype_val.inner continuous_const)).inter
        (isClosed_le continuous_const
          (continuous_subtype_val.inner continuous_const))).measurableSet
  rw [toSphere_eq_ofReal_sphericalArea hs,
    image_coe_setOf (P := fun v : V3 ↦ 0 ≤ ⟪v, n⟫ ∧ 0 ≤ ⟪v, m⟫)]
  have e : {v : V3 | ‖v‖ = 1 ∧ 0 ≤ ⟪v, n⟫ ∧ 0 ≤ ⟪v, m⟫} = geometricLune n m := by
    ext v
    simp only [geometricLune, hemisphere, Set.mem_inter_iff, Set.mem_ofPred_eq]
    tauto
  rw [e, geometricLune_area n m h, geometricLuneAngle]

namespace SphericalTriangle

/-- The closed spherical triangle `T`, as a subset of the unit sphere: the points on the
nonnegative side of the three great circles through pairs of vertices, the sides being oriented by
the normals `x × y`, `y × z`, `z × x`. -/
def region (T : SphericalTriangle) : Set (sphere (0 : V3) 1) :=
  {p : sphere (0 : V3) 1 | 0 ≤ ⟪(p : V3), cross T.x T.y⟫ ∧ 0 ≤ ⟪(p : V3), cross T.y T.z⟫ ∧
    0 ≤ ⟪(p : V3), cross T.z T.x⟫}

/-- **Girard's theorem.** The closed spherical triangle `T.region` has area
`T.alpha + T.beta + T.gamma - π` for the measure `Measure.toSphere` of the Lebesgue measure on
`EuclideanSpace ℝ (Fin 3)`. -/
theorem toSphere_region (T : SphericalTriangle) :
    (volume : Measure V3).toSphere T.region =
      ENNReal.ofReal (T.alpha + T.beta + T.gamma - Real.pi) := by
  have hc : ∀ w : V3, Continuous fun p : sphere (0 : V3) 1 ↦ ⟪(p : V3), w⟫ := fun w ↦
    continuous_subtype_val.inner continuous_const
  have hs : MeasurableSet T.region := by
    rw [region, Set.ofPred_and, Set.ofPred_and]
    exact ((isClosed_le continuous_const (hc _)).inter
      ((isClosed_le continuous_const (hc _)).inter
        (isClosed_le continuous_const (hc _)))).measurableSet
  rw [toSphere_eq_ofReal_sphericalArea hs, region,
    image_coe_setOf (P := fun v : V3 ↦ 0 ≤ ⟪v, cross T.x T.y⟫ ∧ 0 ≤ ⟪v, cross T.y T.z⟫ ∧
      0 ≤ ⟪v, cross T.z T.x⟫)]
  exact congrArg ENNReal.ofReal (sphericalArea_triangleRegion T)

end SphericalTriangle

/-! ### Heights and zones on the unit sphere -/

open Set Real

private abbrev S2 := sphere (0 : V3) 1

private noncomputable abbrev pole := EuclideanSpace.basisFun (Fin 3) ℝ 0

private def heightRegion (u : V3) (s : Set ℝ) : Set V3 :=
  {x | ‖x‖ = 1 ∧ inner ℝ x u ∈ s}

private theorem heightRegion_measurable (u : V3) {s : Set ℝ} (hs : MeasurableSet s) :
    MeasurableSet (heightRegion u s) :=
  (isClosed_eq continuous_norm continuous_const).measurableSet.inter
    ((continuous_id.inner continuous_const).measurable hs)

open Classical in
private theorem cosIndicator (s : Set ℝ) (hs : MeasurableSet s) :
    (∫ t in (0 : ℝ)..π, if cos t ∈ s then sin t else 0) =
      (volume.restrict (Icc (-1 : ℝ) 1)).real s := by
  classical
  let g := s.indicator (fun _ => (1 : ℝ))
  have h := intervalIntegral.integral_comp_mul_deriv_of_deriv_nonpos (a := 0) (b := π) (g := g)
    continuous_cos.continuousOn (fun t _ => hasDerivAt_cos t) (fun t ht => by
      have hmem : t ∈ Ioo 0 π := by simpa [min_eq_left pi_pos.le, max_eq_right pi_pos.le] using ht
      exact neg_nonpos.mpr (sin_nonneg_of_nonneg_of_le_pi hmem.1.le hmem.2.le))
  have he t : (g ∘ cos) t * -sin t = -(if cos t ∈ s then sin t else 0) := by
    by_cases ht : cos t ∈ s <;> simp [g, ht]
  simp only [he, intervalIntegral.integral_neg, cos_zero, cos_pi] at h
  have rev : (∫ t in (1 : ℝ)..(-1), g t) = -(∫ t in (-1 : ℝ)..1, g t) :=
    intervalIntegral.integral_symm (-1) 1
  rw [rev] at h
  have val := neg_injective h
  rw [intervalIntegral.integral_of_le (by norm_num : (-1 : ℝ) ≤ 1)] at val
  rw [Measure.restrict_congr_set Ioc_ae_eq_Icc] at val
  refine val.trans ?_
  change (∫ t, s.indicator (fun _ => (1 : ℝ)) t ∂volume.restrict (Icc (-1 : ℝ) 1)) = _
  exact integral_indicator_one hs

private theorem axis_area (s : Set ℝ) (hs : MeasurableSet s) :
    sphericalArea (heightRegion pole s) = (2 * π) * (volume.restrict (Icc (-1 : ℝ) 1)).real s := by
  classical
  have h (t θ : ℝ) : sphereCoordinates t θ ∈ heightRegion pole s ↔ cos t ∈ s := by
    change (‖sphereCoordinates t θ‖ = 1 ∧ inner ℝ (sphereCoordinates t θ) pole ∈ s) ↔ _
    rw [sphereCoordinates_unit, EuclideanSpace.inner_basisFun_real]; simp [sphereCoordinates]
  simp only [sphericalArea, h, cosIndicator s hs, intervalIntegral.integral_const,
    sub_zero, smul_eq_mul]

private theorem area_height (u : V3) (hu : ‖u‖ = 1) (s : Set ℝ) (hs : MeasurableSet s) :
    sphericalArea (heightRegion u s) = (2 * π) * (volume.restrict (Icc (-1 : ℝ) 1)).real s := by
  let e := (ℝ ∙ (u - pole))ᗮ.reflection
  have eu : e u = pole := Submodule.reflection_sub (hu.trans
    ((EuclideanSpace.basisFun (Fin 3) ℝ).norm_eq_one 0).symm)
  have transport (x : V3) : e x ∈ heightRegion pole s ↔ x ∈ heightRegion u s := by
    change (‖e x‖ = 1 ∧ inner ℝ (e x) pole ∈ s) ↔ _
    rw [← eu, e.norm_map, e.inner_map_map]; rfl
  have im : e '' heightRegion u s = heightRegion pole s := by
    ext x; constructor
    · rintro ⟨y, hy, rfl⟩; exact (transport y).mpr hy
    · intro hx; refine ⟨e.symm x, (transport _).mp ?_, e.apply_symm_apply x⟩
      simpa using hx
  rw [← sphericalArea_isometry e _ (heightRegion_measurable u hs), im, axis_area _ hs]

/-- **Surface area projected onto any diameter of the unit sphere.**
Let $u$ be any unit vector in real Euclidean three-space. The height $x\mapsto\langle x,u\rangle$
transports ordinary surface area on the unit sphere to $2\pi$ times Lebesgue measure restricted
to $[-1,1]$. In particular the identity concerns every Borel set of heights, not merely intervals;
single height levels, including the two poles, have zero area.

Source: Karlin and Peres, *Game Theory, Alive*,
[author draft](https://homes.cs.washington.edu/~karlin/GameTheoryBook.pdf), 13 December 2016,
Exercise 3.12, p. 72, attributes proportionality of spherical-zone area to Archimedes. The
measure identity for Borel height sets and its unit-sphere constant are derived here. -/
theorem sphere_height_area_map (u : V3) (hu : ‖u‖ = 1) :
    Measure.map (fun x : sphere (0 : V3) 1 => inner ℝ (x : V3) u) (volume : Measure V3).toSphere =
      ENNReal.ofReal (2 * π) • volume.restrict (Icc (-1 : ℝ) 1) := by
  ext s hs
  have mh : Measurable (fun x : S2 => inner ℝ (x : V3) u) :=
    (continuous_subtype_val.inner continuous_const).measurable
  rw [Measure.map_apply mh hs, toSphere_eq_ofReal_sphericalArea (mh hs)]
  change ENNReal.ofReal (sphericalArea ((↑) '' {x : S2 | inner ℝ (x : V3) u ∈ s})) = _
  rw [image_coe_setOf (P := fun v : V3 => inner ℝ v u ∈ s),
    show {v : V3 | ‖v‖ = 1 ∧ inner ℝ v u ∈ s} = heightRegion u s from rfl,
    area_height u hu s hs, ENNReal.ofReal_mul (by positivity)]
  change _ * ENNReal.ofReal ((volume.restrict (Icc (-1 : ℝ) 1)) s).toReal =
    _ * (volume.restrict (Icc (-1 : ℝ) 1)) s
  rw [ENNReal.ofReal_toReal (measure_ne_top _ _)]

/-- **Archimedes' zone area between two parallel planes.**
Fix a unit normal $u$ in real Euclidean three-space and real heights $a\ge-1$ and $b\le1$.
The region $a\le\langle x,u\rangle\le b$ on the unit sphere has ordinary surface area
$2\pi(b-a)$ when $a\le b$, and zero if $b<a$. The planes may coincide or touch the poles.

Source: Karlin and Peres, *Game Theory, Alive*,
[author draft](https://homes.cs.washington.edu/~karlin/GameTheoryBook.pdf), 13 December 2016,
Exercise 3.12, p. 72, cites Archimedes' area proportionality for parallel planes. Its explicit
unit-sphere normalization and the closed endpoints are verified here. -/
theorem toSphere_zone (u : V3) (hu : ‖u‖ = 1) {a b : ℝ} (ha : -1 ≤ a) (hb : b ≤ 1)
    : (volume : Measure V3).toSphere {x : sphere (0 : V3) 1 |
      inner ℝ (x : V3) u ∈ Icc a b} = ENNReal.ofReal (2 * π * (b-a)) := by
  have h := congrArg (fun m : Measure ℝ => m (Icc a b)) (sphere_height_area_map u hu)
  have mh : Measurable (fun x : S2 => inner ℝ (x : V3) u) :=
    (continuous_subtype_val.inner continuous_const).measurable
  rw [Measure.map_apply mh measurableSet_Icc,
    smul_apply, smul_eq_mul, Measure.restrict_apply measurableSet_Icc,
    inter_eq_left.mpr (Icc_subset_Icc ha hb), Real.volume_Icc] at h
  rw [ENNReal.ofReal_mul (by positivity : 0 ≤ 2 * π)]
  exact h

local notation "V2" => EuclideanSpace ℝ (Fin 2)

private noncomputable def flatten (x : S2) : V2 := !₂[(x : V3) 0, (x : V3) 1]

private theorem flatten_meas : Measurable flatten := by unfold flatten; fun_prop

private theorem flatten_disk (x : S2) : flatten x ∈ closedBall (0 : V2) 1 := by
  have h := norm_eq_of_mem_sphere x
  have h3 := EuclideanSpace.real_norm_sq_eq (x : V3)
  rw [h, Fin.sum_univ_three] at h3
  have h2 := EuclideanSpace.real_norm_sq_eq (flatten x)
  rw [Fin.sum_univ_two] at h2
  change ‖flatten x‖ ^ 2 = (x : V3) 0 ^ 2 + (x : V3) 1 ^ 2 at h2
  rw [mem_closedBall_zero_iff]; nlinarith [sq_nonneg ((x : V3) 2), norm_nonneg (flatten x)]

/-- **Orthogonal projection of normalized unit-sphere area to the plane.**
In real Euclidean three-space, divide ordinary surface area on the unit sphere by $4\pi$ and
retain the first two coordinates of each sphere point. The resulting Borel measure on the
plane is the projected sphere law, not uniform planar area.

Source: Karlin and Peres, *Game Theory, Alive*,
[author draft](https://homes.cs.washington.edu/~karlin/GameTheoryBook.pdf), 13 December 2016,
Exercise 3.12, p. 72, recalls Archimedes' spherical-zone formula. This normalized pushforward
is the measure used here to state the geometric projection law. -/
noncomputable def projectedSphereLaw : Measure V2 :=
  Measure.map (fun x : sphere (0 : V3) 1 => (!₂[(x : V3) 0, (x : V3) 1] : V2))
    (ENNReal.ofReal ((4 * π)⁻¹) • (volume : Measure V3).toSphere)

/-- **The planar projection of uniform sphere area has uniform linear marginals.**
Project the unit sphere in real Euclidean three-space orthogonally to its first two
coordinates. Push forward surface area divided by $4\pi$ under that projection. The resulting
probability measure is concentrated on the closed unit disk. For every planar unit vector $v$,
the scalar projection $y\mapsto\langle y,v\rangle$ has law $\tfrac12$ times Lebesgue measure
on $[-1,1]$. The disk law is not assumed to be planar Lebesgue measure.

Source: Karlin and Peres, *Game Theory, Alive*,
[author draft](https://homes.cs.washington.edu/~karlin/GameTheoryBook.pdf), 13 December 2016,
Exercise 3.12, p. 72, cites the spherical-zone area theorem. The disk probability and its
Borel pushforward identities in all planar directions are geometric consequences derived here. -/
theorem projected_disk_marginals :
    let μ := projectedSphereLaw
    IsProbabilityMeasure μ ∧ (∀ᵐ y ∂μ, y ∈ closedBall 0 1) ∧
      ∀ v : V2, ‖v‖ = 1 → Measure.map (fun y => inner ℝ y v) μ =
        ENNReal.ofReal (1/2) • volume.restrict (Icc (-1 : ℝ) 1) := by
  intro μ
  have hm (v : V2) (hv : ‖v‖ = 1) : Measure.map (fun y => inner ℝ y v) μ =
      ENNReal.ofReal (1/2) • volume.restrict (Icc (-1 : ℝ) 1) := by
    let u : V3 := !₂[v 0, v 1, 0]
    have h2 := EuclideanSpace.real_norm_sq_eq v
    rw [hv, Fin.sum_univ_two] at h2
    have hu : ‖u‖ = 1 := by
      apply (sq_eq_sq₀ (norm_nonneg _) zero_le_one).mp
      simpa [u, EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_three] using h2.symm
    have dot (x : S2) : inner ℝ (flatten x) v = inner ℝ (x : V3) u := by
      simp [flatten, u, PiLp.inner_apply, Fin.sum_univ_two, Fin.sum_univ_three]
    have im : Measurable (fun y : V2 => inner ℝ y v) :=
      (continuous_id.inner continuous_const).measurable
    change Measure.map _ (Measure.map flatten _) = _
    rw [Measure.map_map im flatten_meas, show (fun y : V2 => inner ℝ y v) ∘ flatten =
        (fun x : S2 => inner ℝ (x : V3) u) from funext dot,
      Measure.map_smul _ (continuous_subtype_val.inner continuous_const).measurable.aemeasurable,
      sphere_height_area_map u hu, smul_smul, ← ENNReal.ofReal_mul (by positivity)]
    congr 2; field_simp [pi_ne_zero]; ring
  refine ⟨?_, (ae_map_iff flatten_meas.aemeasurable isClosed_closedBall.measurableSet).mpr
    (Filter.Eventually.of_forall flatten_disk), hm⟩
  constructor
  let v := EuclideanSpace.basisFun (Fin 2) ℝ 0
  have mass := congrArg (fun m : Measure ℝ => m univ)
    (hm v ((EuclideanSpace.basisFun (Fin 2) ℝ).norm_eq_one 0))
  have measurableHeight : Measurable (fun y : V2 => inner ℝ y v) :=
    (continuous_id.inner continuous_const).measurable
  rw [Measure.map_apply measurableHeight MeasurableSet.univ,
    preimage_univ, smul_apply, smul_eq_mul, Measure.restrict_apply_univ, Real.volume_Icc,
    ← ENNReal.ofReal_mul (by norm_num)] at mass
  simpa only [show (1/2 : ℝ)*(1 - -1) = 1 by norm_num, ENNReal.ofReal_one] using mass

/-- **All scalar marginals after an affine transformation of the disk law.**
Let $Y$ have the planar law obtained by projecting normalized area from the unit sphere in
three-space. For any real linear map $A$ of the plane, translation $b$, and planar vector $v$,
the scalar $\langle b+AY,v\rangle$ has the law of $\langle b,v\rangle+\|A^*v\|U$, where
$U$ is uniform on $[-1,1]$ and $A^*$ is the Euclidean adjoint. No invertibility or unit-length
assumption is needed; if $A^*v=0$ this is a point mass.

Source: Karlin and Peres, *Game Theory, Alive*,
[author draft](https://homes.cs.washington.edu/~karlin/GameTheoryBook.pdf), 13 December 2016,
Exercise 3.12, p. 72, cites the spherical-zone proportionality. The marginal formula for
affine images, including singular ones, is derived here from the planar projection law. -/
theorem projectedSphereLaw_affine_marginal (A : V2 →L[ℝ] V2) (b v : V2) :
    Measure.map (fun y : V2 => inner ℝ (b + A y) v) projectedSphereLaw =
      Measure.map (fun t : ℝ => inner ℝ b v + ‖A.adjoint v‖ * t)
        (ENNReal.ofReal (1/2) • volume.restrict (Icc (-1 : ℝ) 1)) := by
  let w := A.adjoint v
  obtain ⟨u, hu, repr⟩ : ∃ u : V2, ‖u‖ = 1 ∧ ‖w‖ • u = w := by
    by_cases hw : w = 0
    · exact ⟨EuclideanSpace.basisFun (Fin 2) ℝ 0,
        (EuclideanSpace.basisFun (Fin 2) ℝ).norm_eq_one 0, by simp [hw]⟩
    · exact ⟨NormedSpace.normalize w, NormedSpace.norm_normalize hw,
        NormedSpace.norm_smul_normalize w⟩
  let scale (t : ℝ) := inner ℝ b v + ‖w‖ * t
  have comp : (fun y : V2 => inner ℝ (b + A y) v) = scale ∘ (fun y => inner ℝ y u) := by
    funext y
    rw [inner_add_left, ← A.adjoint_inner_right]
    change inner ℝ b v + inner ℝ y w = inner ℝ b v + ‖w‖ * inner ℝ y u
    rw [← real_inner_smul_right, repr]
  have height_meas : Measurable (fun y : V2 => inner ℝ y u) :=
    (continuous_id.inner continuous_const).measurable
  rw [comp, ← Measure.map_map (show Measurable scale by dsimp [scale]; fun_prop) height_meas,
    projected_disk_marginals.2.2 u hu]

end InnerProductGeometry
