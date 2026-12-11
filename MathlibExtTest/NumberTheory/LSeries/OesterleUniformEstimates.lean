/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.NumberTheory.LSeries.OesterleUniformEstimates

/-! Tests for `MathlibExt.NumberTheory.LSeries.OesterleUniformEstimates`. -/

namespace OesterleUniformEstimatesTest

#check @MetaMathlibExt.OesterleFundamentalIdentity.exists_closingErrorTerms_le_of_fundamental

-- With `ε = 1`, every `λ ≥ λ₀` gives the bound `|h/U| ≤ 1` for `-d` fundamental with `d > 4`
-- and `P = ∅`.
example (M : ℝ) : ∃ lam₀ : ℝ, ∀ lam : ℝ, lam₀ ≤ lam → ∀ d : ℕ,
    ImaginaryQuadraticDiscriminant.IsFundamentalImaginaryQuadraticDiscriminant (-(d : ℤ)) →
    4 < d → Real.exp (lam * MetaMathlibExt.gaussClassNumber (-(d : ℤ))) ≤ d →
    |(MetaMathlibExt.gaussClassNumber (-(d : ℤ)) : ℝ) /
      MetaMathlibExt.OesterleFundamentalIdentity.oesterleU d
        (MetaMathlibExt.gaussClassNumber (-(d : ℤ)))| ≤ 1 := by
  obtain ⟨lam₀, H⟩ :=
    MetaMathlibExt.OesterleFundamentalIdentity.exists_closingErrorTerms_le_of_fundamental M one_pos
  refine ⟨lam₀, fun lam hlam d hD hd4 hd => ?_⟩
  have hcard : ((∅ : Finset ℕ).card : ℝ) ≤
      Real.logb 2 (MetaMathlibExt.gaussClassNumber (-(d : ℤ)) : ℝ) + 1 := by
    rw [Finset.card_empty, Nat.cast_zero]
    obtain ⟨C, -, HC⟩ := MetaMathlibExt.OesterleFundamentalIdentity.exists_closingPrimes_bounds
    have hh : (1 : ℝ) ≤ MetaMathlibExt.gaussClassNumber (-(d : ℤ)) := by
      exact_mod_cast (HC d hD).1
    linarith [Real.logb_nonneg (b := 2) (by norm_num) hh]
  exact (H lam hlam d ∅ hD hd4 (by simp) hcard hd).1

end OesterleUniformEstimatesTest
