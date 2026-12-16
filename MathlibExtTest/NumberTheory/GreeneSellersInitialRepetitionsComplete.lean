/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
import MathlibExt.NumberTheory.GreeneSellersInitialRepetitionsComplete

namespace MetaMathlibExt.GreeneSellersInitialRepetitionsCompleteTest

open scoped BigOperators

/-! ### Positive tests for `initialRepetitions_values_zero_one` -/

example :
    MetaMathlibExt.initialRepetitionsC2 0 = 0 ∧ MetaMathlibExt.initialRepetitionsC2 1 = 1 :=
  ⟨MetaMathlibExt.initialRepetitions_values_zero_one.1,
   MetaMathlibExt.initialRepetitions_values_zero_one.2.1⟩

/-! ### Nonzero positive tests for `initialRepetitionsC2_five_mul_add_two_even` -/

example : Even (MetaMathlibExt.initialRepetitionsC2 (5 * 0 + 2)) :=
  MetaMathlibExt.initialRepetitionsC2_five_mul_add_two_even 0

example : Even (MetaMathlibExt.initialRepetitionsC2 (5 * 1 + 2)) :=
  MetaMathlibExt.initialRepetitionsC2_five_mul_add_two_even 1

example : Even (MetaMathlibExt.initialRepetitionsC2 (5 * 2 + 2)) :=
  MetaMathlibExt.initialRepetitionsC2_five_mul_add_two_even 2

/-! ### Nonzero positive tests for `initialRepetitionsC2_prime_mul_add_even` -/

example : Even (MetaMathlibExt.initialRepetitionsC2 (5 * 1 + 2)) :=
  MetaMathlibExt.initialRepetitionsC2_prime_mul_add_even 5 2 1 (by decide) (by omega)
    (Finset.mem_Icc.mpr ⟨by omega, by omega⟩)
    (by rintro ⟨x, hx⟩; fin_cases x <;> exact absurd hx (by decide))
    (by rintro ⟨x, hx⟩; fin_cases x <;> exact absurd hx (by decide))

example : Even (MetaMathlibExt.initialRepetitionsC2 (11 * 0 + 8)) :=
  MetaMathlibExt.initialRepetitionsC2_prime_mul_add_even 11 8 0 (by decide) (by omega)
    (Finset.mem_Icc.mpr ⟨by omega, by omega⟩)
    (by rintro ⟨x, hx⟩; fin_cases x <;> exact absurd hx (by decide))
    (by rintro ⟨x, hx⟩; fin_cases x <;> exact absurd hx (by decide))

/-! ### Nonzero positive tests for `andrews_rogersRamanujan_first_dissection` -/

example :
    QPochhammer.qPochhammerInf (((1 / 2 : ℂ) ^ 2)) (((1 / 2 : ℂ) ^ 2))
        (by norm_num) *
      ∑' j : ℕ, (1 / 2 : ℂ) ^ (j ^ 2) / ∏ i ∈ Finset.range j, (1 - (1 / 2 : ℂ) ^ (i + 1)) =
    ∑' l : ℤ, ((1 / 2 : ℂ) ^ (60 * l ^ 2 + 4 * l) - (1 / 2 : ℂ) ^ (60 * l ^ 2 + 44 * l + 8) +
      (1 / 2 : ℂ) ^ (60 * l ^ 2 + 16 * l + 1) - (1 / 2 : ℂ) ^ (60 * l ^ 2 + 64 * l + 17)) :=
  MetaMathlibExt.andrews_rogersRamanujan_first_dissection (1 / 2 : ℂ) (by norm_num)

example :
    QPochhammer.qPochhammerInf (((-1 / 3 : ℂ) ^ 2)) (((-1 / 3 : ℂ) ^ 2))
        (by norm_num) *
      ∑' j : ℕ, (-1 / 3 : ℂ) ^ (j ^ 2) / ∏ i ∈ Finset.range j, (1 - (-1 / 3 : ℂ) ^ (i + 1)) =
    ∑' l : ℤ, ((-1 / 3 : ℂ) ^ (60 * l ^ 2 + 4 * l) - (-1 / 3 : ℂ) ^ (60 * l ^ 2 + 44 * l + 8) +
      (-1 / 3 : ℂ) ^ (60 * l ^ 2 + 16 * l + 1) - (-1 / 3 : ℂ) ^ (60 * l ^ 2 + 64 * l + 17)) :=
  MetaMathlibExt.andrews_rogersRamanujan_first_dissection (-1 / 3 : ℂ) (by norm_num)

/-! ### Nonzero positive tests for `andrews_rogersRamanujan_second_dissection` -/

example :
    QPochhammer.qPochhammerInf (((1 / 2 : ℂ) ^ 2)) (((1 / 2 : ℂ) ^ 2))
        (by norm_num) *
      ∑' j : ℕ, (1 / 2 : ℂ) ^ (j ^ 2 + j) / ∏ i ∈ Finset.range j, (1 - (1 / 2 : ℂ) ^ (i + 1)) =
    ∑' l : ℤ, ((1 / 2 : ℂ) ^ (60 * l ^ 2 + 8 * l) - (1 / 2 : ℂ) ^ (60 * l ^ 2 + 32 * l + 4) +
      (1 / 2 : ℂ) ^ (60 * l ^ 2 + 28 * l + 3) - (1 / 2 : ℂ) ^ (60 * l ^ 2 + 52 * l + 11)) :=
  MetaMathlibExt.andrews_rogersRamanujan_second_dissection (1 / 2 : ℂ) (by norm_num)

example :
    QPochhammer.qPochhammerInf (((-1 / 3 : ℂ) ^ 2)) (((-1 / 3 : ℂ) ^ 2))
        (by norm_num) *
      ∑' j : ℕ, (-1 / 3 : ℂ) ^ (j ^ 2 + j) / ∏ i ∈ Finset.range j, (1 - (-1 / 3 : ℂ) ^ (i + 1)) =
    ∑' l : ℤ, ((-1 / 3 : ℂ) ^ (60 * l ^ 2 + 8 * l) - (-1 / 3 : ℂ) ^ (60 * l ^ 2 + 32 * l + 4) +
      (-1 / 3 : ℂ) ^ (60 * l ^ 2 + 28 * l + 3) - (-1 / 3 : ℂ) ^ (60 * l ^ 2 + 52 * l + 11)) :=
  MetaMathlibExt.andrews_rogersRamanujan_second_dissection (-1 / 3 : ℂ) (by norm_num)

/-! ### Negative boundary test: dropping `h8` in `initialRepetitionsC2_prime_mul_add_even` fails -/

/-- At `p = 5, r = 1, n = 0`, all hypotheses of `initialRepetitionsC2_prime_mul_add_even` hold
except `¬ IsSquare ((8 * r + 1 : ℕ) : ZMod p)` (`8 * 1 + 1 = 9 = 3 ^ 2` mod `5`), and the parity
conclusion fails because `initialRepetitionsC2 1 = 1` is odd. -/
example :
    Nat.Prime 5 ∧ 5 ≤ 5 ∧ 1 ∈ Finset.Icc 1 (5 - 1) ∧
    ¬ IsSquare ((16 * 1 + 1 : ℕ) : ZMod 5) ∧
    IsSquare ((8 * 1 + 1 : ℕ) : ZMod 5) ∧
    ¬ Even (MetaMathlibExt.initialRepetitionsC2 (5 * 0 + 1)) := by
  refine ⟨by decide, by omega, Finset.mem_Icc.mpr ⟨by omega, by omega⟩,
    by rintro ⟨x, hx⟩; fin_cases x <;> exact absurd hx (by decide), ⟨3, by decide⟩, ?_⟩
  have h1 : MetaMathlibExt.initialRepetitionsC2 1 = 1 :=
    MetaMathlibExt.initialRepetitions_values_zero_one.2.1
  rw [show 5 * 0 + 1 = 1 by decide, h1]
  decide

end MetaMathlibExt.GreeneSellersInitialRepetitionsCompleteTest
