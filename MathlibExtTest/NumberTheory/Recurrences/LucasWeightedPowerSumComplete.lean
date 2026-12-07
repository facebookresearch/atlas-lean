/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.NumberTheory.Recurrences.LucasWeightedPowerSumComplete

namespace MetaMathlibExt.Test

private def fibParams : LucasSequenceParams := ⟨1, -1, by decide⟩
private def pellParams : LucasSequenceParams := ⟨2, -1, by decide⟩
private def lucas31Params : LucasSequenceParams := ⟨3, 1, by decide⟩
private def lucas21Params : LucasSequenceParams := ⟨2, 1, by decide⟩
private def nonCoprimeParams : LucasSequenceParams := ⟨6, 3, by decide⟩

-- Positive nonzero tests for `padicValInt_lucasU_of_dvd_discr`.
example :
    padicValInt 5 (lucasU fibParams 10) =
      padicValNat 5 10 + padicValInt 5 (lucasU fibParams 5) - 1 ∧
    padicValInt 5 (lucasU fibParams 5) = 1 := by
  have h := padicValInt_lucasU_of_dvd_discr fibParams (by decide) (by decide)
    (by decide : IsCoprime (1 : ℤ) (-1)) (by decide : Nat.Prime 5)
    (by decide : (5 : ℤ) ∣ 1 ^ 2 - 4 * (-1)) (n := 10) (by decide)
  exact ⟨h.1 (by decide), h.2.2 (by decide)⟩

example : padicValInt 5 (lucasU fibParams 7) = 0 := by
  have h := padicValInt_lucasU_of_dvd_discr fibParams (by decide) (by decide)
    (by decide : IsCoprime (1 : ℤ) (-1)) (by decide : Nat.Prime 5)
    (by decide : (5 : ℤ) ∣ 1 ^ 2 - 4 * (-1)) (n := 7) (by decide)
  exact h.2.1 (by decide)

example :
    padicValInt 2 (lucasU pellParams 4) =
      padicValNat 2 4 + padicValInt 2 (lucasU pellParams 2) - 1 := by
  have h := padicValInt_lucasU_of_dvd_discr pellParams (by decide) (by decide)
    (by decide : IsCoprime (2 : ℤ) (-1)) (by decide : Nat.Prime 2)
    (by decide : (2 : ℤ) ∣ 2 ^ 2 - 4 * (-1)) (n := 4) (by decide)
  exact h.1 (by decide)

-- Positive nonzero tests for `one_add_two_mul_pow_eq_lucasU_pow_iff`.
example : 1 + 2 * lucas31Params.p ^ 3 = lucasU lucas31Params 5 ^ 1 := by
  rw [one_add_two_mul_pow_eq_lucasU_pow_iff lucas31Params (Or.inl rfl) (by decide)
    (by decide) (by decide) (by decide)]
  exact Or.inr (Or.inr (Or.inr (Or.inr ⟨rfl, rfl, rfl, rfl, rfl⟩)))

example : 1 + 2 * lucas21Params.p ^ 2 = lucasU lucas21Params 3 ^ 2 := by
  rw [one_add_two_mul_pow_eq_lucasU_pow_iff lucas21Params (Or.inl rfl) (by decide)
    (by decide) (by decide) (by decide)]
  exact Or.inr (Or.inr (Or.inl ⟨rfl, rfl, rfl, rfl, rfl⟩))

example : 1 + 2 * lucas31Params.p ^ 2 ≠ lucasU lucas31Params 4 ^ 1 := by
  rw [ne_eq, one_add_two_mul_pow_eq_lucasU_pow_iff lucas31Params (Or.inl rfl) (by decide)
    (by decide) (by decide) (by decide)]
  decide

-- Positive nonzero tests for `weighted_power_sum_ne_lucasU_pow`.
example :
    ∑ j ∈ Finset.Icc (1 : ℕ) 3, (j : ℤ) * lucasU pellParams j ^ 2 ≠ lucasU pellParams 4 ^ 2 :=
  weighted_power_sum_ne_lucasU_pow pellParams (Or.inl ⟨rfl, by decide⟩)
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)

example :
    ∑ j ∈ Finset.Icc (1 : ℕ) 4, (j : ℤ) * lucasU lucas31Params j ^ 1 ≠
      lucasU lucas31Params 5 ^ 2 :=
  weighted_power_sum_ne_lucasU_pow lucas31Params (Or.inr ⟨rfl, by decide⟩)
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)

-- Negative boundary test 1: dropping `IsCoprime P.p P.q` in `padicValInt_lucasU_of_dvd_discr`.
-- All other hypotheses hold (`1 ≤ 6`, `|3 + 1| ≤ 6`, `3` prime, `3 ∣ 24`, `1 ≤ 2`, `¬ 3 ∣ 2`),
-- yet `padicValInt 3 (lucasU ⟨6, 3⟩ 2) = padicValInt 3 6 = 1 ≠ 0`.
example :
    1 ≤ nonCoprimeParams.p ∧
    |nonCoprimeParams.q + 1| ≤ nonCoprimeParams.p ∧
    Nat.Prime 3 ∧
    (3 : ℤ) ∣ nonCoprimeParams.p ^ 2 - 4 * nonCoprimeParams.q ∧
    ¬ (3 ∣ 2) ∧
    padicValInt 3 (lucasU nonCoprimeParams 2) ≠ 0 := by
  refine ⟨by decide, by decide, by decide, by decide, by decide, ?_⟩
  have hU2 : lucasU nonCoprimeParams 2 = 6 := by decide
  rw [hU2]
  have : Fact (Nat.Prime 3) := ⟨by decide⟩
  have hval : padicValInt 3 (6 : ℤ) = 1 := by
    have h6 : (6 : ℤ) = (3 : ℕ) * 2 := by norm_num
    rw [h6, padicValInt.mul (by decide) (by decide), padicValInt.self (by decide),
      padicValInt.eq_zero_of_not_dvd (by decide)]
  omega

-- Negative boundary test 2: dropping `3 ≤ k` to `k = 2` in `weighted_power_sum_ne_lucasU_pow`.
-- All other hypotheses hold (`y = -1`, `2 ≤ x`, `0 < n, p, q ≤ 11`), yet equality holds:
-- `1 * U_1 + 2 * U_2 = 1 + 4 = 5 = U_3`.
example :
    (pellParams.q = -1 ∧ 2 ≤ pellParams.p) ∧
    ∑ j ∈ Finset.Icc (1 : ℕ) 2, (j : ℤ) * lucasU pellParams j ^ 1 = lucasU pellParams 3 ^ 1 := by
  refine ⟨⟨rfl, by decide⟩, ?_⟩
  decide

end MetaMathlibExt.Test
