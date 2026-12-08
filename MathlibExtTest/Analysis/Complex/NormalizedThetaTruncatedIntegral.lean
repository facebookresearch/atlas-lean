/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Analysis.Complex.NormalizedThetaTruncatedIntegral

open Complex Matrix MeasureTheory
open scoped ENNReal

variable {g : ℕ}

-- One period matrix: if `a ≤ ∫ f_X` for every natural `X`, then `a ≤ ∫ ℓ⁺ - ∫ ℓ⁻` in `EReal`.
example {τ : Matrix (Fin g) (Fin g) ℂ} (hτ : τ ∈ Siegel.upperHalfSpace g) (a : ℝ)
    (h : ∀ X : ℕ, a ≤
      ∫ pq in (Set.univ.pi fun _ ↦ Set.Ico (0 : ℝ) 1) ×ˢ (Set.univ.pi fun _ ↦ Set.Ico (0 : ℝ) 1),
        Real.log (max (Real.exp (-(X : ℝ)))
          ‖Siegel.normalizedTheta τ (τ *ᵥ (ofReal ∘ pq.1) + ofReal ∘ pq.2)‖)) :
    (a : EReal) ≤
      ((∫⁻ pq in (Set.univ.pi fun _ ↦ Set.Ico (0 : ℝ) 1) ×ˢ
          (Set.univ.pi fun _ ↦ Set.Ico (0 : ℝ) 1),
          (ENNReal.log ‖Siegel.normalizedTheta τ (τ *ᵥ (ofReal ∘ pq.1) + ofReal ∘ pq.2)‖ₑ).toENNReal
          : ℝ≥0∞) : EReal) -
        ((∫⁻ pq in (Set.univ.pi fun _ ↦ Set.Ico (0 : ℝ) 1) ×ˢ
          (Set.univ.pi fun _ ↦ Set.Ico (0 : ℝ) 1),
          (-ENNReal.log ‖Siegel.normalizedTheta τ (τ *ᵥ (ofReal ∘ pq.1) + ofReal ∘ pq.2)‖ₑ).toENNReal
          : ℝ≥0∞) : EReal) := by
  have := Siegel.le_average_integral_log_enorm_normalizedTheta_of_forall_le
    (ι := Unit) (τ := fun _ ↦ τ) (fun _ ↦ hτ) a (by simpa using h)
  simpa using this

-- With Bost's chain closed by `main`'s bound `∫ ℓ⁺ ≤ ∫ ℓ⁻`: such an `a` is at most `0`.
example {τ : Matrix (Fin g) (Fin g) ℂ} (hτ : τ ∈ Siegel.upperHalfSpace g) (a : ℝ)
    (h : ∀ X : ℕ, a ≤
      ∫ pq in (Set.univ.pi fun _ ↦ Set.Ico (0 : ℝ) 1) ×ˢ (Set.univ.pi fun _ ↦ Set.Ico (0 : ℝ) 1),
        Real.log (max (Real.exp (-(X : ℝ)))
          ‖Siegel.normalizedTheta τ (τ *ᵥ (ofReal ∘ pq.1) + ofReal ∘ pq.2)‖)) :
    a ≤ 0 := by
  have h1 := Siegel.le_average_integral_log_enorm_normalizedTheta_of_forall_le
    (ι := Unit) (τ := fun _ ↦ τ) (fun _ ↦ hτ) a (by simpa using h)
  simp only [Fintype.card_unit, Nat.cast_one, inv_one, EReal.coe_one, one_mul,
    Finset.univ_unique, Finset.sum_singleton] at h1
  have h2 := (Siegel.integral_log_enorm_normalizedTheta_nonpos hτ).2.2
  have h3 : ((∫⁻ pq in (Set.univ.pi fun _ ↦ Set.Ico (0 : ℝ) 1) ×ˢ
          (Set.univ.pi fun _ ↦ Set.Ico (0 : ℝ) 1),
          (ENNReal.log ‖Siegel.normalizedTheta τ (τ *ᵥ (ofReal ∘ pq.1) + ofReal ∘ pq.2)‖ₑ).toENNReal
          : ℝ≥0∞) : EReal) -
        ((∫⁻ pq in (Set.univ.pi fun _ ↦ Set.Ico (0 : ℝ) 1) ×ˢ
          (Set.univ.pi fun _ ↦ Set.Ico (0 : ℝ) 1),
          (-ENNReal.log ‖Siegel.normalizedTheta τ (τ *ᵥ (ofReal ∘ pq.1) + ofReal ∘ pq.2)‖ₑ).toENNReal
          : ℝ≥0∞) : EReal) ≤ 0 :=
    EReal.sub_nonpos.2 (EReal.coe_ennreal_le_coe_ennreal_iff.2 h2)
  exact_mod_cast h1.trans h3

#print axioms Siegel.le_average_integral_log_enorm_normalizedTheta_of_forall_le
