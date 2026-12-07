/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.NumberTheory.Digits.KaprekarUniqueCycle

/-!
# Tests for the unique-cycle criterion

In base seven the only pairs that can be periodic are $(3,1)$, $(5,1)$ and $(5,3)$.
Check directly that all three belong to the orbit of $(3,1)$, independently of the criterion.
-/

namespace MetaMathlibExt

open Function

local notation "K₇" => kaprekarFourDigitStep 7

-- Verify the orbit property independently from the odd-coordinate restriction and the step values.
example : ∃ c ∈ kaprekarFourDigitStates 7, c ∈ periodicPts K₇ ∧
    ∀ d ∈ kaprekarFourDigitStates 7, d ∈ periodicPts K₇ → ∃ k, K₇^[k] c = d := by
  obtain ⟨-, -, -, h₀, h₁, h₂⟩ := kaprekarFourDigitStep_examples
  have htwo : K₇^[2] (3, 1) = (5, 3) := by
    rw [iterate_succ_apply', iterate_one, h₀, h₁]
  have hthree : K₇^[3] (3, 1) = (3, 1) := by
    rw [iterate_succ_apply', htwo, h₂]
  refine ⟨(3, 1), mem_fourDigitStates.mpr (by decide),
    mk_mem_periodicPts (by decide : 0 < 3) hthree, ?_⟩
  rintro ⟨a, b⟩ hstate hper
  obtain ⟨⟨-, ha, -⟩, hab, hb, ⟨i, hi⟩, ⟨j, hj⟩⟩ :=
    kaprekar_periodic_state_strict_odd (by decide) (by decide) hstate hper
  have hcases : (a, b) = (3, 1) ∨ (a, b) = (5, 1) ∨ (a, b) = (5, 3) := by
    simp only [Prod.mk.injEq]
    omega
  rcases hcases with h | h | h
  · exact ⟨0, (iterate_zero_apply K₇ (3, 1)).trans h.symm⟩
  · exact ⟨1, (by rw [iterate_one, h₀, h])⟩
  · exact ⟨2, htwo.trans h.symm⟩

-- Check the numerical side separately.
example : (7 : ℕ) = 3 ∨ 7 = 5 ∨ 7 = 7 := by decide

-- Client example: the public criterion applies in the first excluded odd base.
example : ¬ ∃ c ∈ kaprekarFourDigitStates 9, c ∈ periodicPts (kaprekarFourDigitStep 9) ∧
    ∀ d ∈ kaprekarFourDigitStates 9, d ∈ periodicPts (kaprekarFourDigitStep 9) →
      ∃ k, (kaprekarFourDigitStep 9)^[k] c = d :=
  (kaprekar_unique_cycle_iff 9 (by decide) (by decide)).not.mpr (by decide)

end MetaMathlibExt
