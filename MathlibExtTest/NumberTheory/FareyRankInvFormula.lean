/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.NumberTheory.FareyRankInvFormula
import Mathlib.Tactic.FieldSimp

open MathlibExt.NumberTheory.FareyNumeratorWanted

namespace MathlibExtTest.NumberTheory.FareyRankInvFormula

private theorem rank_unit_eq_denominator_sum (n k : ℕ) (hk : 0 < k) :
    fareyRank n (1 / (k : ℚ)) =
      ∑ j ∈ Finset.Icc 1 n, ((Finset.Ioc (j * k) n).filter j.Coprime).card := by
  have hkq : (k : ℚ) ≠ 0 := by exact_mod_cast hk.ne'
  have heq : (1 : ℚ) / k = 2 / ((2 * k : ℕ) : ℚ) := by
    push_cast
    field_simp
  rw [heq, fareyRank_eq_sum_fareyNumeratorCountBelow]
  refine Finset.sum_congr rfl fun j hj => ?_
  rw [fareyNumeratorCountBelow_two_div_eq_card_Ioc n j (2 * k) (Finset.mem_Icc.mp hj).1 (by omega),
    mul_left_comm j 2 k, Nat.mul_div_cancel_left (j * k) (by decide)]

-- `F_5` has `1/5, 1/4, 1/3, 2/5` below `1/2`, so the rank of `1/2` is `4`.
example : fareyRank 5 (1 / (2 : ℕ)) = 4 := by
  rw [rank_unit_eq_denominator_sum 5 2 (by decide)]
  decide +kernel

-- At `n = 5` and `k = 2` the sums run over `j ≤ 2` and the right-hand side is
-- `5 * (1 + 1/2) - 2 * (1 + 1) - (0 - 1/2) = 4`, the rank found above.
example : (fareyRank 5 (1 / (2 : ℕ)) : ℚ) =
    (5 : ℕ) * ∑ j ∈ Finset.Icc 1 (5 / 2), (Nat.totient j : ℚ) / j -
      (2 : ℕ) * ∑ j ∈ Finset.Icc 1 (5 / 2), (Nat.totient j : ℚ) -
      ∑ j ∈ Finset.Icc 1 (5 / 2), ∑ d ∈ j.divisors,
        (ArithmeticFunction.moebius d : ℚ) * (((5 % d : ℕ) : ℚ) / d) :=
  fareyRank_inv_formula 2 5 (by norm_num) (by norm_num)

-- For c = 3, k = p = 1, L = 6 and A = 3 * (1 + 1/2 + 2/3) - 4 = 5/2.
-- The denominator counts by numerator (1, 2, 3) are (2, 1, 0), (14, 4, 0), and (12, 3, 0).
private theorem small_ranks :
    fareyRank 3 (1 / (1 : ℕ)) = 3 ∧ fareyRank 21 (1 / (7 : ℕ)) = 18 ∧
      fareyRank 18 (1 / (6 : ℕ)) = 15 := by
  rw [rank_unit_eq_denominator_sum 3 1 (by decide),
    rank_unit_eq_denominator_sum 21 7 (by decide), rank_unit_eq_denominator_sum 18 6 (by decide)]
  decide +kernel

example : (fareyRank 21 (1 / (7 : ℕ)) : ℚ) =
      (fareyRank 3 (1 / (1 : ℕ)) : ℚ) + 6 * (5 / 2) ∧
    (fareyRank 21 (1 / (7 : ℕ)) : ℚ) - fareyRank 3 (1 / (1 : ℕ)) = fareyRank 18 (1 / (6 : ℕ)) ∧
    (fareyRank 18 (1 / (6 : ℕ)) : ℚ) / 6 = 5 / 2 := by
  obtain ⟨h₁, h₂, h₃⟩ := small_ranks
  simp only [h₁, h₂, h₃]
  norm_num

-- Client: instantiate the increment and its two equivalent expressions.
example : (fareyRank 21 (1 / (7 : ℕ)) : ℚ) =
      (fareyRank 3 (1 / (1 : ℕ)) : ℚ) + 6 * (5 / 2) ∧
    (fareyRank 21 (1 / (7 : ℕ)) : ℚ) - fareyRank 3 (1 / (1 : ℕ)) = fareyRank 18 (1 / (6 : ℕ)) ∧
    (fareyRank 18 (1 / (6 : ℕ)) : ℚ) / 6 = 5 / 2 := by
  have hIcc : Finset.Icc 1 3 = ({1, 2, 3} : Finset ℕ) := by decide
  have hL : (Finset.Icc 1 3).lcm id = 6 := by decide
  have hφ₂ : Nat.totient 2 = 1 := by decide
  have hφ₃ : Nat.totient 3 = 2 := by decide
  have hA : ((3 : ℕ) : ℚ) * ∑ j ∈ Finset.Icc 1 3, (Nat.totient j : ℚ) / j -
      ∑ j ∈ Finset.Icc 1 3, (Nat.totient j : ℚ) = 5 / 2 := by
    simp only [hIcc, Finset.sum_insert (by decide : 1 ∉ ({2, 3} : Finset ℕ)),
      Finset.sum_insert (by decide : 2 ∉ ({3} : Finset ℕ)), Finset.sum_singleton,
      Nat.totient_one, hφ₂, hφ₃]
    norm_num
  have h := fareyRank_inv_add_lcm 3 1 1 (by decide) (by decide) (by decide)
  dsimp only at h
  rw [hL, hA] at h
  exact h

end MathlibExtTest.NumberTheory.FareyRankInvFormula
