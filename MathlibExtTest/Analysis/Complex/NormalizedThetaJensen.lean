/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Analysis.Complex.NormalizedThetaJensen

open Complex Matrix MeasureTheory

variable {g : ℕ}

-- On Siegel's fundamental domain: `∫ log |F_τ| ≤ 0` over the torus `(ℝ^g / ℤ^g)²`, represented by
-- `[0, 1)^g × [0, 1)^g`, as `∫ ℓ⁺ < ∞` and `∫ ℓ⁺ ≤ ∫ ℓ⁻`.
example {τ : Matrix (Fin g) (Fin g) ℂ} (hτ : τ ∈ Siegel.fundamentalDomain g) :
    ∫⁻ pq in (Set.univ.pi fun _ ↦ Set.Ico (0 : ℝ) 1) ×ˢ (Set.univ.pi fun _ ↦ Set.Ico (0 : ℝ) 1),
        (ENNReal.log ‖Siegel.normalizedTheta τ (τ *ᵥ (ofReal ∘ pq.1) + ofReal ∘ pq.2)‖ₑ).toENNReal ≤
      ∫⁻ pq in (Set.univ.pi fun _ ↦ Set.Ico (0 : ℝ) 1) ×ˢ (Set.univ.pi fun _ ↦ Set.Ico (0 : ℝ) 1),
        (-ENNReal.log
          ‖Siegel.normalizedTheta τ (τ *ᵥ (ofReal ∘ pq.1) + ofReal ∘ pq.2)‖ₑ).toENNReal :=
  (Siegel.integral_log_enorm_normalizedTheta_nonpos hτ.1).2.2

-- `log |F_τ|` is bounded above, and is `-∞` exactly at the zeros of `F_τ`.
example {τ : Matrix (Fin g) (Fin g) ℂ} (hτ : τ ∈ Siegel.upperHalfSpace g) :
    ∃ C : ℝ, ∀ p q : Fin g → ℝ,
      ENNReal.log ‖Siegel.normalizedTheta τ (τ *ᵥ (ofReal ∘ p) + ofReal ∘ q)‖ₑ ≤ C :=
  Siegel.exists_log_enorm_normalizedTheta_mulVec_add_le hτ

example (z : ℂ) : ENNReal.log ‖z‖ₑ = ⊥ ↔ z = 0 := by
  simp

-- Where `F_τ` does not vanish, the logarithm is the real logarithm of `|F_τ|`.
example (z : ℂ) (hz : z ≠ 0) : ENNReal.log ‖z‖ₑ = (Real.log ‖z‖ : EReal) := by
  rw [← ofReal_norm, ENNReal.log_ofReal_of_pos (norm_pos_iff.2 hz)]

-- For `g = 0`, `F_τ = 1`, so `log |F_τ| = 0` and both parts of the integral vanish.
example (τ : Matrix (Fin 0) (Fin 0) ℂ) (p q : Fin 0 → ℝ) :
    ENNReal.log ‖Siegel.normalizedTheta τ (τ *ᵥ (ofReal ∘ p) + ofReal ∘ q)‖ₑ = 0 := by
  simp [Siegel.normalizedTheta, Siegel.normalizedThetaTerm, dotProduct]

#print axioms Siegel.exists_log_enorm_normalizedTheta_mulVec_add_le
#print axioms Siegel.integral_log_enorm_normalizedTheta_nonpos
