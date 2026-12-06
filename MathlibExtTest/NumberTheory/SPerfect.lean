/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.NumberTheory.SPerfect

/-!
# Tests for weighted perfect numbers
-/

namespace MetaMathlibExt

-- The weights on the proper divisors of six can give a negative integer.
example : IsSPerfect {-2, -1} (-6) := by
  apply (isSPerfect_iff _ _).mpr
  refine ⟨by decide, fun d => if d = 2 then -2 else -1, ?_, by decide⟩
  intro d _
  by_cases h : d = 2 <;> simp [h]

example (S : Set ℤ) : ¬ IsSPerfect S 1 := by
  intro h
  exact (by decide : ¬ 1 < (1 : ℤ).natAbs) ((isSPerfect_iff S 1).mp h).1

-- Part (a), with negative input: the blocks at `24` and `5 * 24` sum to zero.
-- The coefficient of the top divisor must be `+1`, not `-1`.
example : IsSPerfect {-1, 1} (-120) := by
  apply (isSPerfect_neg_one_one_iff_signed_divisor_sum_zero _).mpr
  refine ⟨by decide, fun d => if d ∈ ({1, 2, 3, 5, 10, 15, 24, 120} : Finset ℕ) then 1 else -1,
    ?_, by decide, by decide, by decide⟩
  intro d _
  dsimp only
  split_ifs <;> simp

-- Part (b): `4 * 3 = 12` lifts to `4 * 3 ^ 3 = 108`.
-- The negative weights occur at `2, 12` in the first block and `18, 108` in the second.
example : IsSPerfect {-1, 1} 108 := by
  apply (isSPerfect_neg_one_one_iff_signed_divisor_sum_zero _).mpr
  refine ⟨by decide, fun d => if d ∈ ({2, 12, 18, 108} : Finset ℕ) then -1 else 1,
    ?_, by decide, by decide, by decide⟩
  intro d _
  dsimp only
  split_ifs <;> simp

example : IsSPerfect {-1, 1} ((4 : ℤ) * (3 : ℕ) ^ (2 * 2 - 1)) := by
  exact (isSPerfect_neg_one_one_mul_prime_pow 4 3 (by decide) (by decide)).2
    isSPerfect_neg_one_one_twelve 2 (by decide)

end MetaMathlibExt
