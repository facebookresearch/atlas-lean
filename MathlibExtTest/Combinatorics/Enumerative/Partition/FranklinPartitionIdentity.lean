/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Combinatorics.Enumerative.Partition.FranklinPartitionIdentity

/-! Regression tests for Franklin's partition identity. -/

namespace MetaMathlibExt

private def repeatedSix : Nat.Partition 6 :=
  Nat.Partition.ofSums 6 ([2, 2, 1, 1] : Multiset ℕ) (by decide)

private def divisibleSix : Nat.Partition 6 :=
  Nat.Partition.ofSums 6 ([4, 2] : Multiset ℕ) (by decide)

-- The marked sizes are different on the two sides, but each side marks exactly two.
example : (repeatedSix.parts.toFinset.filter fun a => 2 ≤ repeatedSix.parts.count a) = {1, 2} := by
  decide

example : (divisibleSix.parts.toFinset.filter fun a => 2 ∣ a) = {2, 4} := by decide

-- With base 1 each size is marked, regardless of its multiplicity.
example : (repeatedSix.parts.toFinset.filter fun a => 1 ≤ repeatedSix.parts.count a) = {1, 2} := by
  decide

example : (repeatedSix.parts.toFinset.filter fun a => 1 ∣ a) = {1, 2} := by decide

-- The empty partition contributes once for zero marked sizes.
example : (Finset.univ.filter fun p : Nat.Partition 0 =>
    (p.parts.toFinset.filter fun a => 4 ≤ p.parts.count a).card = 0).card = 1 := by decide

example : (Finset.univ.filter fun p : Nat.Partition 0 =>
    (p.parts.toFinset.filter fun a => 4 ∣ a).card = 0).card = 1 := by decide

-- Client of the general theorem for a composite base and positive weight.
example : (Finset.univ.filter fun p : Nat.Partition 8 =>
    (p.parts.toFinset.filter fun a => 4 ≤ p.parts.count a).card = 1).card =
    (Finset.univ.filter fun p : Nat.Partition 8 =>
      (p.parts.toFinset.filter fun a => 4 ∣ a).card = 1).card :=
  card_partition_franklin 4 1 8 (by decide)

end MetaMathlibExt
