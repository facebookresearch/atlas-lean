/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import Mathlib.Tactic.NormNum.Basic
import MathlibExt.NumberTheory.HarmonicValuation

/-! # Tests for Lengyel's elementary symmetric sum identity and valuation bound -/

namespace MetaMathlibExtTest.HarmonicElemSymm

open MetaMathlibExt

private theorem valuation_two : padicValRat 2 (2 : ℚ) = 1 := by
  change padicValRat 2 ((2 : ℕ) : ℚ) = 1
  exact padicValRat.self (by decide)

-- With N = 1 only the upper endpoint contributes; the lower endpoint 2 is excluded.
example : harmonicElemSymm 3 1 1 = 1 / 3 := by
  rw [harmonicElemSymm_one_eq_harmonic_sub]
  change harmonic (2 + 1) - harmonic 2 = _
  rw [harmonic_succ, add_sub_cancel_left]
  norm_num

-- For k = 1, the two reciprocals sum to 3/2 and the bound is attained.
example : harmonicElemSymm 2 2 1 = 3 / 2 ∧
    (Nat.stirlingFirst 3 2 : ℚ) / (Nat.factorial 2 : ℚ) = 3 / 2 := by
  exact ⟨harmonicElemSymm_two_two.1, by decide +kernel⟩

example : padicValRat 2 (harmonicElemSymm 2 2 1) = -1 ∧
    -((1 : ℤ) * Nat.log 2 2) = -1 := by
  have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  have h3 : padicValRat 2 (3 : ℚ) = 0 := by
    change padicValRat 2 ((3 : ℕ) : ℚ) = 0
    rw [padicValRat.of_nat, multiplicity_eq_zero_of_not_dvd (by decide : ¬ (2 : ℕ) ∣ 3)]
    rfl
  refine ⟨?_, by decide⟩
  rw [harmonicElemSymm_two_two.1, padicValRat.div (by norm_num) (by norm_num),
    h3, valuation_two, zero_sub]

-- For k = n = 2, there is only one pair, and the inequality is strict.
example : harmonicElemSymm 2 2 2 = 1 / 2 ∧
    (Nat.stirlingFirst 3 3 : ℚ) / (Nat.factorial 2 : ℚ) = 1 / 2 := by
  exact ⟨harmonicElemSymm_two_two.2, by decide +kernel⟩

example : padicValRat 2 (harmonicElemSymm 2 2 2) = -1 ∧
    -((2 : ℤ) * Nat.log 2 2) = -2 := by
  have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  refine ⟨?_, by decide⟩
  rw [harmonicElemSymm_two_two.2, one_div, padicValRat.inv, valuation_two]

example : harmonicElemSymm 2 2 2 = (Nat.stirlingFirst 3 3 : ℚ) / (Nat.factorial 2 : ℚ) ∧
    -((2 : ℤ) * Nat.log 2 2) ≤ padicValRat 2 (harmonicElemSymm 2 2 2) :=
  harmonicElemSymm_self_eq_and_padicValRat_ge 2 2 (by decide) (by decide)

end MetaMathlibExtTest.HarmonicElemSymm
