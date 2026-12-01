/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Combinatorics.Enumerative.Partition.RegularTripartitionCongruencesTwo
import MathlibExt.Combinatorics.Enumerative.Partition.RamanujanPartitionCongruence

open MetaMathlibExt

-- The first index for p = 5 is 18. Independently, counting odd parts in three
-- colors gives 8896; check that the parity agrees using the triangular-number API.
example : 2 ∣ regularTripartitionCount 2 (3 * 5 ^ (2 * 0 + 1) * (5 * 0 + 1) +
    (5 ^ (2 * 0 + 2) - 1) / 8) ↔ 2 ∣ (8896 : ℕ) := by
  norm_num
  apply (regularTripartitionCount_two_even_iff _).2
  intro t ht
  have h := two_mul_choose_two_succ t
  rw [ht] at h
  have hs : t ≤ 5 := by
    by_contra! hs
    have ht6 : 6 ≤ t := by omega
    have h42 : 6 * 7 ≤ t * (t + 1) := Nat.mul_le_mul ht6 (by omega)
    omega
  have ht' : t = 0 ∨ t = 1 ∨ t = 2 ∨ t = 3 ∨ t = 4 ∨ t = 5 := by omega
  rcases ht' with rfl | rfl | rfl | rfl | rfl | rfl <;> norm_num at h

-- The neighboring triangular size 15 gives odd parity, so the check is not vacuous.
example : ¬ 2 ∣ regularTripartitionCount 2 15 := fun h ↦
  (regularTripartitionCount_two_even_iff _).1 h 5 (by decide)

example : 2 ∣ regularTripartitionCount 2 18 := by
  simpa using regularTripartitionCount_two_prime_ge_five_even 5 0 0 1
    (by decide) (by decide) (by decide) (by decide)
