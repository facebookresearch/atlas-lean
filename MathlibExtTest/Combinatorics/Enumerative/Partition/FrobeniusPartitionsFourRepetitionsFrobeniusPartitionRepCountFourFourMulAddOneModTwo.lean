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

An independent enumeration of row pairs checks the odd case at weight one and the even case
at weight nine. A client also uses the negative pentagonal index `-1` at weight twenty-one.
-/

namespace MathlibExtTest.Combinatorics.Enumerative.Partition

open MetaMathlibExt

-- List the sums of rows of length `r` and sum at most `budget`, once per row.
-- The final argument is the largest allowed entry; each entry occurs at most four times.
private def rowSums (r budget : ℕ) : ℕ → List ℕ
  | 0 => if r ≤ 4 then [0] else []
  | i + 1 => (List.range (min r 4 + 1)).flatMap fun copies =>
      let weight := copies * (i + 1)
      if weight ≤ budget then
        (rowSums (r - copies) (budget - weight) i).map (weight + ·)
      else []

-- Count ordered row pairs of the same length whose sums add to `n - r`.
private def referenceCount (n : ℕ) : ℕ :=
  ((List.range (n + 1)).map fun r =>
    let budget := n - r
    let sums := rowSums r budget budget
    (sums.map fun a => (sums.filter fun b => a + b == budget).length).sum).sum

example : referenceCount 1 = 1 ∧ referenceCount 9 = 142 := by decide +kernel

example : frobeniusPartitionRepCount 4 (4 * 0 + 1) % 2 = referenceCount 1 % 2 := by
  rw [show referenceCount 1 % 2 = 1 by decide +kernel]
  exact (frobeniusPartitionRepCount_four_four_mul_add_one_mod_two 0).2 ⟨0, by decide⟩

example : frobeniusPartitionRepCount 4 (4 * 2 + 1) % 2 = referenceCount 9 % 2 := by
  rw [show referenceCount 9 % 2 = 0 by decide +kernel]
  have hNotOdd : ¬ frobeniusPartitionRepCount 4 (4 * 2 + 1) % 2 = 1 := by
    intro hOdd
    obtain ⟨k, hk⟩ := (frobeniusPartitionRepCount_four_four_mul_add_one_mod_two 2).1 hOdd
    rw [mul_assoc] at hk
    omega
  omega

example : frobeniusPartitionRepCount 4 (4 * 5 + 1) % 2 = 1 :=
  (frobeniusPartitionRepCount_four_four_mul_add_one_mod_two 5).2 ⟨-1, by decide⟩

end MathlibExtTest.Combinatorics.Enumerative.Partition
