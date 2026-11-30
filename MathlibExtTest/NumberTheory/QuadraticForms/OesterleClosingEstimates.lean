/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.NumberTheory.QuadraticForms.OesterleClosingEstimates

/-! Tests for `MathlibExt.NumberTheory.QuadraticForms.OesterleClosingEstimates`. -/

open Real

namespace OesterleClosingEstimatesTest

#check @MetaMathlibExt.exists_closingErrorTerms_le

/-- The estimates hold for every larger `λ`: from `d ≥ e^{λh}` with `λ ≥ λ₁`, the first error
term `h/U` is at most `ε`. -/
example (M : ℝ) {ε : ℝ} (hε : 0 < ε) :
    ∃ lam₁ : ℝ, ∀ lam ≥ lam₁, ∀ (d m : ℝ) (h : ℕ), 1 ≤ h → 1 ≤ m →
      m ≤ √((h : ℝ) / 2) + 1 → exp (lam * h) ≤ d → |h / (√d / 2) ^ (1 / m)| ≤ ε := by
  obtain ⟨lam₁, H⟩ := MetaMathlibExt.exists_closingErrorTerms_le M hε
  refine ⟨max lam₁ 0, fun lam hlam d m h hh hm hmh hd => ?_⟩
  have hh1 : (0 : ℝ) ≤ h := by positivity
  have hd' : exp (lam₁ * h) ≤ d :=
    (exp_le_exp.mpr (mul_le_mul_of_nonneg_right ((le_max_left _ _).trans hlam) hh1)).trans hd
  have hcard : ((∅ : Finset ℕ).card : ℝ) ≤ logb 2 h + 1 := by
    have := logb_nonneg (b := 2) (x := h) (by norm_num) (by exact_mod_cast hh)
    simp only [Finset.card_empty, Nat.cast_zero]
    linarith
  exact (H d m h ∅ hh hm hmh (by simp) hcard hd').1

/-- With no primes, the two sums over `P` vanish. -/
example (d : ℝ) :
    (log d)⁻¹ * log (∏ p ∈ (∅ : Finset ℕ), ((1 - (p : ℝ) ^ (-(1 / 4) : ℝ)) ^ 2)⁻¹) = 0 := by
  simp

end OesterleClosingEstimatesTest
