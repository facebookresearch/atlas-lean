/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib

/-! # Laws with density: scaling and sums of independent variables -/

@[expose] public section

open MeasureTheory ProbabilityTheory Filter Topology

noncomputable section

namespace Domains.Biology.ShapeConformationalRatio.GevCore

/- Scaling a law with density: `c X` has density `φ (y / c) / c`. -/
theorem map_mul_left_withDensity {φ : ℝ → ℝ} (hφ : Measurable φ) {c : ℝ} (hc : 0 < c) :
    (volume.withDensity fun x => ENNReal.ofReal (φ x)).map (c * ·) =
      volume.withDensity fun y => ENNReal.ofReal (φ (y / c) / c) := by
  refine Measure.ext_of_lintegral _ fun ψ hψ => ?_
  have hm : Measurable (c * · : ℝ → ℝ) := measurable_const_mul c
  rw [lintegral_map hψ hm, lintegral_withDensity_eq_lintegral_mul _ (by fun_prop) (by fun_prop),
    lintegral_withDensity_eq_lintegral_mul _ (by fun_prop) hψ]
  have h := Real.map_volume_mul_left (a := c) hc.ne'
  have key : ∫⁻ y, (ψ y * ENNReal.ofReal (φ (y / c) / c)) =
      ENNReal.ofReal c⁻¹ * ∫⁻ y, ψ y * ENNReal.ofReal (φ (y / c)) := by
    rw [← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
    congr 1; funext y
    rw [div_eq_mul_inv (φ _), ENNReal.ofReal_mul' (by positivity)]
    ring
  have key2 : ∫⁻ x, (ψ (c * x) * ENNReal.ofReal (φ x)) =
      ∫⁻ y, ψ y * ENNReal.ofReal (φ (y / c)) ∂(volume.map (c * ·)) := by
    rw [lintegral_map (by fun_prop) hm]
    congr 1; funext x
    rw [mul_div_cancel_left₀ _ hc.ne']
  simp only [Pi.mul_apply]
  simp_rw [mul_comm (ENNReal.ofReal _) (ψ _)]
  rw [key, key2, h, lintegral_smul_measure, abs_of_pos (inv_pos.2 hc), smul_eq_mul]


/- `HasLaw` of a scaled variable with density. -/
theorem hasLaw_mul_left_withDensity {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {X : Ω → ℝ} {φ : ℝ → ℝ} (hφ : Measurable φ) {c : ℝ} (hc : 0 < c)
    (hX : HasLaw X (volume.withDensity fun x => ENNReal.ofReal (φ x)) P) :
    HasLaw (fun ω => c * X ω) (volume.withDensity fun y => ENNReal.ofReal (φ (y / c) / c)) P := by
  have h := (⟨(measurable_const_mul c).aemeasurable,
    map_mul_left_withDensity hφ hc⟩ : HasLaw (c * ·) _ (volume.withDensity fun x => ENNReal.ofReal
        (φ x))).comp hX
  exact h

/- The law of a sum of independent variables with densities. -/
theorem hasLaw_add_withDensity {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {X Y : Ω → ℝ} {φ ψ : ℝ → ℝ} (hφ : Measurable φ) (hψ : Measurable ψ)
    (hX : HasLaw X (volume.withDensity fun x => ENNReal.ofReal (φ x)) P)
    (hY : HasLaw Y (volume.withDensity fun x => ENNReal.ofReal (ψ x)) P)
    (hXY : IndepFun X Y P) [IsFiniteMeasure P] :
    HasLaw (fun ω => X ω + Y ω)
      (volume.withDensity fun x => ∫⁻ y, ENNReal.ofReal (φ y) * ENNReal.ofReal (ψ (x - y))) P := by
  have h := IndepFun.hasLaw_fun_add hX hY hXY
  rw [conv_withDensity_eq_lconvolution (by fun_prop) (by fun_prop)] at h
  have e : ((fun x => ENNReal.ofReal (φ x)) ⋆ₗ[volume] fun x => ENNReal.ofReal (ψ x)) =
      fun x => ∫⁻ y, ENNReal.ofReal (φ y) * ENNReal.ofReal (ψ (x - y)) := by
    funext x; rw [lconvolution_def]
    simp only [neg_add_eq_sub]
  rwa [e] at h



/- A probability density has an integrable real density. -/
theorem integrable_of_hasLaw_withDensity {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {X : Ω → ℝ} {φ : ℝ → ℝ} (hφ : Measurable φ) (hφ0 : ∀ x, 0 ≤ φ x)
    (hX : HasLaw X (volume.withDensity fun x => ENNReal.ofReal (φ x)) P) : Integrable φ := by
  have : IsProbabilityMeasure (volume.withDensity fun x => ENNReal.ofReal (φ x)) :=
    hX.isProbabilityMeasure_iff.1 inferInstance
  refine ⟨hφ.aestronglyMeasurable, ?_⟩
  rw [hasFiniteIntegral_iff_ofReal (Eventually.of_forall hφ0)]
  have h := measure_univ (μ := volume.withDensity fun x => ENNReal.ofReal (φ x))
  rw [withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ] at h
  rw [h]; exact ENNReal.one_lt_top


end Domains.Biology.ShapeConformationalRatio.GevCore
