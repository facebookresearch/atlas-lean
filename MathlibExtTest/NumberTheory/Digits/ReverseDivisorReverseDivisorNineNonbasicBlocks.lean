/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

import MathlibExt.NumberTheory.Digits.ReverseDivisorReverseDivisorNineNonbasicBlocks

/-! # Tests for the outer blocks of reverse divisors with quotient nine -/

open MathlibExt.NumberTheory.Digits.ReverseDivisorWanted

-- `10891089 = 1089 1089` is a non-basic reverse divisor with quotient nine.
example : Nat.reverseDigits 10 10891089 = 9 * 10891089 := by decide

private theorem not_basic_10891089 : ∀ r : ℕ, 10891089 ≠ 11 * (10 ^ (r + 2) - 1) := by
  intro r h
  rcases Nat.lt_or_ge r 4 with hr | hr
  · interval_cases r <;> norm_num at h
  · have := Nat.pow_le_pow_right (by norm_num : 1 ≤ 10) (show 6 ≤ r + 2 by omega)
    omega

-- Its outer block is `S_0 = 1089`, so the reversal of `11 n` ends with `11`.
example : Nat.reverseDigits 10 (11 * 10891089) % 100 = 11 :=
  (((reverseDivisor_nine_nonbasic_blocks 10891089 (by decide) (by decide)
    not_basic_10891089).2 0 ⟨4, 1089, by decide, by decide⟩ (by decide)).1 rfl).2

-- `10989010989 = 10989 0 10989` has the outer block `S_1 = 10989`.
example : Nat.reverseDigits 10 ((10 ^ 2 + 1) * 10989010989) % 10 ^ 3 = 11 :=
  (((reverseDivisor_nine_blocks 10989010989 (by decide) (by decide)).2 1
    ⟨6, 10989, by decide, by decide⟩ (by decide)).2 le_rfl).2

-- The general form also covers the basic reverse divisors themselves.
example : ∃ r : ℕ, (∃ t m : ℕ, m < 10 ^ t ∧ 1089 = (11 * (10 ^ (r + 2) - 1)) * 10 ^ t + m) ∧
    1089 % 10 ^ (r + 4) = 11 * (10 ^ (r + 2) - 1) :=
  (reverseDivisor_nine_blocks 1089 (by decide) (by decide)).1
