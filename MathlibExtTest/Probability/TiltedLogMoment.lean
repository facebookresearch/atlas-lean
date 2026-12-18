/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Probability.TiltedLogMoment
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.MeasureTheory.Constructions.BorelSpace.ContinuousLinearMap
import Mathlib.Analysis.InnerProductSpace.PiL2

open MathlibExt.Probability MeasureTheory Real Filter

variable {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω) [IsProbabilityMeasure μ]

-- The constant variable has unit power moment but zero logarithmic drift.
example (α : ℝ) (ha : 0 < α) : ¬ 0 < (∫ _ : Ω, (1 : ℝ) ^ α * log 1 ∂μ) := by
  rw [tilted_log_moment_pos_iff (X := fun _ => 1) measurable_const
    (Eventually.of_forall fun _ => zero_le_one) ha (by simp) (by simp)]
  simp

-- Specialization to the non-arithmetic logarithmic norm condition for a random recursion.
-- In fact it suffices to exclude the integer lattice itself.
example {d : ℕ} (M : Ω → (EuclideanSpace ℝ (Fin d) →L[ℝ] EuclideanSpace ℝ (Fin d))ˣ)
    (hM : Measurable M) (α : ℝ) (ha : 0 < α)
    (h4 : ∀ a b : ℝ, 0 < b → μ {ω | ∃ k : ℤ,
      log ‖(M ω : EuclideanSpace ℝ (Fin d) →L[ℝ] EuclideanSpace ℝ (Fin d))‖ = a + (k : ℝ) * b} < 1)
    (h5 : (∫ ω, ‖(M ω : EuclideanSpace ℝ (Fin d) →L[ℝ] EuclideanSpace ℝ (Fin d))‖ ^ α ∂μ) = 1)
    (h6 : Integrable (fun ω =>
      ‖(M ω : EuclideanSpace ℝ (Fin d) →L[ℝ] EuclideanSpace ℝ (Fin d))‖ ^ α *
        |log ‖(M ω : EuclideanSpace ℝ (Fin d) →L[ℝ] EuclideanSpace ℝ (Fin d))‖|) μ) :
    0 < ∫ ω, ‖(M ω : EuclideanSpace ℝ (Fin d) →L[ℝ] EuclideanSpace ℝ (Fin d))‖ ^ α *
      log ‖(M ω : EuclideanSpace ℝ (Fin d) →L[ℝ] EuclideanSpace ℝ (Fin d))‖ ∂μ := by
  let X (ω : Ω) := ‖(M ω : EuclideanSpace ℝ (Fin d) →L[ℝ] EuclideanSpace ℝ (Fin d))‖
  have hm : Measurable (Units.val : (EuclideanSpace ℝ (Fin d) →L[ℝ]
      EuclideanSpace ℝ (Fin d))ˣ → _) := Measurable.of_comap_le le_rfl
  have hx : Measurable X := (hm.comp hM).norm
  apply (tilted_log_moment_pos_iff hx (Eventually.of_forall fun _ => norm_nonneg _) ha h5 h6).mpr
  intro he
  apply (h4 0 1 zero_lt_one).not_ge
  rw [← measure_univ (μ := μ)]
  apply measure_mono_ae
  filter_upwards [he] with ω hω
  intro _
  exact ⟨0, by change log (X ω) = _; simp [hω]⟩

-- No larger finite power moment can equal one in the nondegenerate case.
example {X : Ω → ℝ} (hm : Measurable X) (h0 : ∀ᵐ ω ∂μ, 0 ≤ X ω)
    (hne : ¬ ∀ᵐ ω ∂μ, X ω = 1) {α β : ℝ} (ha : 0 < α) (hab : α < β)
    (h : (∫ ω, X ω ^ α ∂μ) = 1) (hl : Integrable (fun ω => X ω ^ α * |log (X ω)|) μ)
    (hi : Integrable (fun ω => X ω ^ β) μ) : 1 < ∫ ω, X ω ^ β ∂μ := by
  have hp := (tilted_log_moment_pos_iff hm h0 ha h hl).mpr hne
  exact (lt_add_of_pos_right _ (mul_pos (sub_pos.mpr hab) hp)).trans_le
    (moment_lower_of_tilt hm h0 ha h hl (ha.trans hab) hi)
