/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Combinatorics.Enumerative.Partition.RegularTripartitionCongruencesTwo

open MetaMathlibExt

-- The first index for p = 5 is 18. Independently, counting odd parts in three
-- colors gives 8896; check that the parity agrees using the triangular-number API.
example : 2 ∣ regularTripartitionCount 2 (3 * 5 ^ (2 * 0 + 1) * (5 * 0 + 1) +
    (5 ^ (2 * 0 + 2) - 1) / 8) ↔ 2 ∣ (8896 : ℕ) := by
  norm_num
  rw [regularTripartitionCount_eq_tripleRegularPartitionCount, Nat.dvd_iff_mod_eq_zero]
  by_contra h
  obtain ⟨t, ht⟩ := (tripleTwo_odd_iff_triangular 18).mp (by omega)
  have hchoose : 18 = (t + 1).choose 2 := by
    simpa only [Nat.choose_two_right, Nat.add_sub_cancel, mul_comm (t + 1) t] using ht
  -- Eighteen lies strictly between the triangular numbers 15 and 21.
  by_cases ht5 : t ≤ 5
  · have hle := Nat.choose_le_choose 2 (show t + 1 ≤ 6 by omega)
    rw [← hchoose, show (6 : ℕ).choose 2 = 15 by decide] at hle
    omega
  · have hle := Nat.choose_le_choose 2 (show 7 ≤ t + 1 by omega)
    rw [← hchoose, show (7 : ℕ).choose 2 = 21 by decide] at hle
    omega

-- The neighboring triangular size 15 gives odd parity, so the check is not vacuous.
example : ¬ 2 ∣ regularTripartitionCount 2 15 := by
  rw [regularTripartitionCount_eq_tripleRegularPartitionCount, Nat.dvd_iff_mod_eq_zero]
  have h := (tripleTwo_odd_iff_triangular 15).mpr ⟨5, by decide⟩
  omega

example : 2 ∣ regularTripartitionCount 2 18 := by
  simpa using regularTripartitionCount_two_prime_ge_five_even 5 0 0 1
    (by decide) (by decide) (by decide) (by decide)
