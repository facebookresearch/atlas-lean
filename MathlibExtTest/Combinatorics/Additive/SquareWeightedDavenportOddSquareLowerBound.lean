/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Combinatorics.Additive.SquareWeightedDavenportOddSquareLowerBound

namespace MetaMathlibExt

private theorem squareSet_nine : squareSet 9 = {1, 4, 7} := by
  ext x
  rw [mem_squareSet_iff]
  simp only [Set.mem_insert_iff, Set.mem_singleton_iff]
  revert x
  decide

-- Four is an allowed representative, but ten is not (even though its residue is a square).
example : (4 : ℕ) ∈ zmodWeightReps (squareSet 9) ∧ (10 : ℕ) ∉ zmodWeightReps (squareSet 9) := by
  simp only [mem_zmodWeightReps, squareSet_nine, Set.mem_insert_iff, Set.mem_singleton_iff]
  decide

-- After padding omitted positions with zero, check the witness `[1, 1, 3, 3]` modulo nine.
example (a b c d : ZMod 9)
    (ha : a ∈ insert 0 (squareSet 9)) (hb : b ∈ insert 0 (squareSet 9))
    (hc : c ∈ insert 0 (squareSet 9)) (hd : d ∈ insert 0 (squareSet 9))
    (hsum : a + b + 3 * c + 3 * d = 0) : a = 0 ∧ b = 0 ∧ c = 0 ∧ d = 0 := by
  simp only [squareSet_nine, Set.mem_insert_iff, Set.mem_singleton_iff] at ha hb hc hd
  revert a b c d
  decide

example : 5 ≤ weightedDavenport (zmodWeightReps (squareSet 9)) (ZMod 9) :=
  weightedDavenport_squareSet_oddSquare_lowerBound 9 (by decide) ⟨4, rfl⟩ ⟨3, rfl⟩

end MetaMathlibExt
