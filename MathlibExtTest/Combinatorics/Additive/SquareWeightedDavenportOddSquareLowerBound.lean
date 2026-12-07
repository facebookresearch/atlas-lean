/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Combinatorics.Additive.SquareWeightedDavenportOddSquareLowerBound
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Data.Fintype.Powerset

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

private theorem onePair_noSquareWeightedZeroSum :
    ¬HasWeightedZeroSum (squareSet 3)
      (fun i : Fin 2 => (ZMod.cast (![1, 1] i : ZMod (3 ^ 2)) : ZMod 3)) := by
  rintro ⟨a, ha, hsum⟩
  have hweight (x : ZMod 3) : x ∈ squareSet 3 → x = 1 := by
    simp only [mem_squareSet_iff]
    revert x
    decide
  have hcast (i : Fin 2) : (ZMod.cast (![1, 1] i : ZMod (3 ^ 2)) : ZMod 3) = 1 := by
    revert i
    decide
  have hsum' : (1 : ZMod 3) + 1 = 0 := by
    simpa only [Fin.sum_univ_two, hcast, hweight _ (ha 0), hweight _ (ha 1), mul_one] using hsum
  exact (by decide : (1 : ZMod 3) + 1 ≠ 0) hsum'

private theorem onePair_isUnit (i : Fin 2) : IsUnit (![1, 1] i : ZMod (3 ^ 2)) := by
  have h : ∀ j : Fin 2, (![1, 1] j : ZMod (3 ^ 2)) = 1 := by decide
  rw [h]
  exact isUnit_one

-- The base case, and a nontrivial lift with a different representative in every position.
example : ¬HasWeightedZeroSumSubseq (squareSet (3 ^ 2)) ![1, 1, 3] :=
  no_squareWeightedSubseq_pair_and_prime_of_reduction 3 2 (by decide) (by decide) ⟨1, rfl⟩
    ![1, 1] onePair_isUnit onePair_noSquareWeightedZeroSum _ (by decide)

example : ¬HasWeightedZeroSumSubseq (squareSet (3 ^ 4)) ![10, 19, 12] :=
  no_squareWeightedSubseq_pair_and_prime_of_reduction 3 4 (by decide) (by decide) ⟨2, rfl⟩
    ![1, 1] onePair_isUnit onePair_noSquareWeightedZeroSum _ (by decide)

-- At the odd exponent 3 the last term alone cancels with weight 9, a nonzero square modulo 27.
example : HasWeightedZeroSumSubseq (squareSet (3 ^ 3)) ![1, 1, 3] := by
  refine ⟨{2}, ⟨2, by simp⟩, fun _ => (3 : ZMod (3 ^ 3)) ^ 2, ?_, ?_⟩
  · intro i hi
    exact mem_squareSet_iff.mpr ⟨(by decide : (3 : ZMod (3 ^ 3)) ^ 2 ≠ 0), 3, rfl⟩
  · rw [Finset.sum_singleton]
    decide

-- At an even exponent a nonunit can cancel on its own, and a cancelling unit pair
-- can cancel without the last term. The corresponding assumptions rule out both supports.
example : HasWeightedZeroSumSubseq (squareSet (3 ^ 2)) ![0, 1, 3] := by
  refine ⟨{0}, ⟨0, by simp⟩, fun _ => 1, ?_, ?_⟩
  · exact fun _ _ => mem_squareSet_iff.mpr ⟨(by decide : (1 : ZMod (3 ^ 2)) ≠ 0), 1, by simp⟩
  · rw [Finset.sum_singleton]
    decide

example : HasWeightedZeroSumSubseq (squareSet (3 ^ 2)) ![1, 8, 3] := by
  refine ⟨{0, 1}, ⟨0, by simp⟩, fun _ => 1, ?_, ?_⟩
  · exact fun _ _ => mem_squareSet_iff.mpr ⟨(by decide : (1 : ZMod (3 ^ 2)) ≠ 0), 1, by simp⟩
  · rw [Finset.sum_insert (by decide : (0 : Fin 3) ∉ ({1} : Finset (Fin 3))), Finset.sum_singleton]
    decide

-- For omitted terms use weight zero. These checks allow both singleton supports and the full pair.
-- Modulo 3 the only nonzero square is 1, so `[1, 1]` cannot cancel.
example (a b : ZMod 3) (ha : a ∈ insert 0 (squareSet 3)) (hb : b ∈ insert 0 (squareSet 3))
    (hsum : a + b = 0) : a = 0 ∧ b = 0 := by
  simp only [Set.mem_insert_iff, mem_squareSet_iff] at ha hb
  revert a b
  decide

-- The same pair works modulo 27 even with the nonunit weight 9 available.
example (a b : ZMod 27) (ha : a ∈ insert 0 (squareSet 27)) (hb : b ∈ insert 0 (squareSet 27))
    (hsum : a + b = 0) : a = 0 ∧ b = 0 := by
  simp only [Set.mem_insert_iff, mem_squareSet_iff] at ha hb
  revert a b
  decide

-- Modulo 15 the pair `[1, 7]` reduces to `[1, 1]` at 3 and `[1, 2]` at 5.
example (a b : ZMod 15) (ha : a ∈ insert 0 (squareSet 15)) (hb : b ∈ insert 0 (squareSet 15))
    (hsum : a + 7 * b = 0) : a = 0 ∧ b = 0 := by
  simp only [Set.mem_insert_iff, mem_squareSet_iff] at ha hb
  revert a b
  decide

example : 3 ≤ weightedDavenport (zmodWeightReps (squareSet 15)) (ZMod 15) :=
  weightedDavenport_squareSet_odd_lowerBound 15 (by decide) ⟨7, rfl⟩

-- Unpack the public support characterization, then check the four possible index sets
-- and the two weights by exhaustive arithmetic. No prime-power descent is used here.
private theorem noSquareWeightedSubseq_pair_of_check {n : ℕ} {S : Fin 2 → ZMod n}
    (hcheck : ∀ (J : Finset (Fin 2)) (a b : ZMod n), J.Nonempty →
      (∀ i ∈ J, (![a, b] i) ≠ 0 ∧ ∃ y : ZMod n, ![a, b] i = y ^ 2) →
      ∑ i ∈ J, ![a, b] i * S i ≠ 0) : ¬HasWeightedZeroSumSubseq (squareSet n) S := by
  rw [hasWeightedZeroSumSubseq_iff]
  rintro ⟨J, hJ, w, hw, hsum⟩
  have hw' : w = ![w 0, w 1] := by
    funext i
    fin_cases i <;> rfl
  rw [hw'] at hw hsum
  exact hcheck J (w 0) (w 1) hJ (fun i hi => mem_squareSet_iff.mp (hw i hi)) hsum

private theorem reducedPair_noSquareWeightedZeroSum :
    ¬HasWeightedZeroSumSubseq (squareSet 3)
      (fun i : Fin 2 => (ZMod.cast (![4, 7] i : ZMod (3 ^ 3)) : ZMod 3)) :=
  noSquareWeightedSubseq_pair_of_check (by decide)

-- Check an even power as well, using a different lift of each term from modulo 3.
example : ¬HasWeightedZeroSumSubseq (squareSet (3 ^ 2)) ![4, 7] :=
  noSquareWeightedSubseq_pair_of_check (by decide)

-- The exhaustive check modulo 27 includes the nonunit square 9.
example : ¬HasWeightedZeroSumSubseq (squareSet (3 ^ 3)) ![4, 7] :=
  noSquareWeightedSubseq_pair_of_check (by decide)

-- A client uses the lift for distinct units which both reduce to 1.
example : ¬HasWeightedZeroSumSubseq (squareSet (3 ^ 3)) ![4, 7] := by
  apply no_squareWeightedSubseq_pair_of_reduction 3 3 (by decide) (by decide) (by decide)
    ![4, 7] ?_ reducedPair_noSquareWeightedZeroSum
  intro i
  fin_cases i
  · exact (ZMod.isUnit_iff_coprime 4 27).mpr (by decide)
  · exact (ZMod.isUnit_iff_coprime 7 27).mpr (by decide)

end MetaMathlibExt
