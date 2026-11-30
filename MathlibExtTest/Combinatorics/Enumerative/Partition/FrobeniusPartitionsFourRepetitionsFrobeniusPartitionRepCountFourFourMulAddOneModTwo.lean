/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Combinatorics.Enumerative.Partition.FrobeniusPartitionsFourRepetitionsFrobeniusPartitionRepCountFourFourMulAddThreeModTwo

/-!
# Tests for the parity of Frobenius partitions of `4n + 1`

Independent checks count fixed rows at weights one and five. The forward client obtains a
pentagonal index at weight one, and the reverse client uses `-1` at weight twenty-one.
-/

namespace MathlibExtTest.Combinatorics.Enumerative.Partition

open MetaMathlibExt

-- The only bounded odd-part partition of 1 is 1.
private theorem weight_one_odd : frobeniusPartitionRepCount 4 1 % 2 = 1 := by
  have h := frobeniusPartitionRepCount_mod_two 4 1
  rw [Nat.ModEq] at h
  exact h.trans (by decide +kernel)

example : ∃ k : ℤ, 5 * k * (3 * k + 1) = 0 := by
  have hOdd : frobeniusPartitionRepCount 4 (4 * 0 + 1) % 2 = 1 := by
    simpa only [Nat.mul_zero, Nat.zero_add] using weight_one_odd
  obtain ⟨k, hk⟩ := (frobeniusPartitionRepCount_four_four_mul_add_one_mod_two 0).1 hOdd
  exact ⟨k, hk.symm.trans (by decide)⟩

-- The bounded odd-part partitions of 5 are 5 and 3 + 1 + 1, but not five ones.
set_option maxRecDepth 4096 in
set_option maxHeartbeats 1000000 in
example : frobeniusPartitionRepCount 4 5 % 2 = 0 := by
  have h := frobeniusPartitionRepCount_mod_two 4 5
  rw [Nat.ModEq] at h
  exact h.trans (by decide +kernel)

example : frobeniusPartitionRepCount 4 (4 * 5 + 1) % 2 = 1 :=
  (frobeniusPartitionRepCount_four_four_mul_add_one_mod_two 5).2 ⟨-1, by decide⟩

end MathlibExtTest.Combinatorics.Enumerative.Partition
