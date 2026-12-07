/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import MathlibExt.NumberTheory.ShortEgyptianFractions.MinimumLength

/-! # Tests for the minimum length of Egyptian expansions -/

open scoped BigOperators

namespace EgyptianFraction

-- The input need not be reduced: `2 / 4` has a one-term expansion.
example : egyptianLength 2 4 = 1 := by
  have h := egyptian_length_is_minimum (a := 2) (b := 4) (by decide) (by decide)
  have hle : egyptianLength 2 4 ≤ 1 := h.2 (show 1 ∈ expansionLengths ((2 : ℚ) / 4) from by
    refine ⟨fun _ ↦ 2, ⟨fun _ ↦ le_rfl, ?_⟩, ?_⟩
    · intro i j hij
      exact ((ne_of_lt hij) (Subsingleton.elim i j)).elim
    · norm_num [Fin.sum_univ_succ])
  have hzero : (0 : ℕ) ∉ expansionLengths ((2 : ℚ) / 4) := by
    rintro ⟨n, _, hn⟩
    norm_num [Fin.sum_univ_zero] at hn
  exact le_antisymm hle (Nat.one_le_iff_ne_zero.mpr fun h0 ↦ hzero (h0 ▸ h.1))

-- `5 / 6 = 1 / 2 + 1 / 3`, but each individual admissible summand is at most `1 / 2`.
example : egyptianLength 5 6 = 2 := by
  have h := egyptian_length_is_minimum (a := 5) (b := 6) (by decide) (by decide)
  have hle : egyptianLength 5 6 ≤ 2 := h.2 (show 2 ∈ expansionLengths ((5 : ℚ) / 6) from by
    refine ⟨fun i ↦ i.val + 2, ⟨?_, ?_⟩, ?_⟩
    · intro i
      change 2 ≤ i.val + 2
      omega
    · intro i j hij
      exact Nat.add_lt_add_right hij 2
    · norm_num [Fin.sum_univ_succ])
  have hzero : (0 : ℕ) ∉ expansionLengths ((5 : ℚ) / 6) := by
    rintro ⟨n, _, hn⟩
    norm_num [Fin.sum_univ_zero] at hn
  have hone : (1 : ℕ) ∉ expansionLengths ((5 : ℚ) / 6) := by
    rintro ⟨n, htwo, hn⟩
    have htwo' : (2 : ℚ) ≤ n 0 := by exact_mod_cast htwo.denominator_ge_two 0
    have hu : (1 : ℚ) / n 0 ≤ 1 / 2 := one_div_le_one_div_of_le (by norm_num) htwo'
    rw [Fin.sum_univ_succ, Fin.sum_univ_zero, add_zero] at hn
    linarith
  have hv := h.1
  by_contra hne
  have ht : egyptianLength 5 6 = 0 ∨ egyptianLength 5 6 = 1 := by omega
  rcases ht with h0 | h1
  · exact hzero (h0 ▸ hv)
  · exact hone (h1 ▸ hv)

end EgyptianFraction
