/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Combinatorics.PaperfoldingReducedComplexityModFourThree

open MathlibExt.Combinatorics.ReducedComplexitiesWanted

local notation "letter" => paperfoldingSeq

private def signature (w : List Bool) : ℕ × ℕ :=
  let r := w.destutter (· ≠ ·)
  (r.length, r.count false)

private def windowSignature (n i : ℕ) : ℕ × ℕ := signature ((List.range' i n).map letter)

private theorem even_bits (j : ℕ) :
    letter (2 * (j + 1)) = !letter (2 * j) ∧ letter (2 * (j + 2)) = letter (2 * j) := by
  constructor
  · rw [paperfoldingSeq_even, paperfoldingSeq_even, ← decide_not, Bool.eq_iff_iff]
    simp only [decide_eq_true_eq]
    omega
  · simp only [paperfoldingSeq_even, show (j + 2) % 2 = j % 2 by omega]

private def pairsThree : Finset (ℕ × ℕ) := {(1, 0), (1, 1), (2, 1), (3, 1), (3, 2)}

private def pairsSeven : Finset (ℕ × ℕ) := {(3, 1), (3, 2), (4, 2), (5, 2), (5, 3)}

-- Enumerate all three-letter windows. For the upper bound the odd-indexed letters
-- can take arbitrary values, since the relative values of the even letters are known.
private theorem upperThree (i : ℕ) : windowSignature 3 i ∈ pairsThree := by
  obtain ⟨j, rfl | rfl⟩ : ∃ j, i = 2 * j ∨ i = 2 * j + 1 := ⟨i / 2, by omega⟩
  · change signature [letter (2 * j), letter (2 * j + 1), letter (2 * (j + 1))] ∈ pairsThree
    rw [(even_bits j).1]
    generalize letter (2 * j) = a, letter (2 * j + 1) = b
    cases a <;> cases b <;> decide +kernel
  · change signature [letter (2 * j + 1), letter (2 * (j + 1)), letter (2 * j + 3)] ∈ pairsThree
    generalize letter (2 * j + 1) = a, letter (2 * (j + 1)) = b, letter (2 * j + 3) = c
    cases a <;> cases b <;> cases c <;> decide +kernel

-- A separate finite enumeration at length seven, the other residue class modulo eight.
private theorem upperSeven (i : ℕ) : windowSignature 7 i ∈ pairsSeven := by
  obtain ⟨j, rfl | rfl⟩ : ∃ j, i = 2 * j ∨ i = 2 * j + 1 := ⟨i / 2, by omega⟩
  · change signature [letter (2 * j), letter (2 * j + 1), letter (2 * (j + 1)),
      letter (2 * j + 3), letter (2 * (j + 2)), letter (2 * j + 5), letter (2 * (j + 3))] ∈
        pairsSeven
    have hlast : letter (2 * (j + 3)) = !letter (2 * j) :=
      (even_bits (j + 2)).1.trans (congrArg Bool.not (even_bits j).2)
    rw [hlast, (even_bits j).1, (even_bits j).2]
    generalize letter (2 * j) = a, letter (2 * j + 1) = b, letter (2 * j + 3) = c,
      letter (2 * j + 5) = d
    cases a <;> cases b <;> cases c <;> cases d <;> decide +kernel
  · change signature [letter (2 * j + 1), letter (2 * (j + 1)), letter (2 * j + 3),
      letter (2 * (j + 2)), letter (2 * j + 5), letter (2 * (j + 3)), letter (2 * j + 7)] ∈
        pairsSeven
    rw [(even_bits (j + 1)).1, (even_bits (j + 1)).2]
    generalize letter (2 * (j + 1)) = a, letter (2 * j + 1) = b, letter (2 * j + 3) = c,
      letter (2 * j + 5) = d, letter (2 * j + 7) = e
    cases a <;> cases b <;> cases c <;> cases d <;> cases e <;> decide +kernel

-- Compute the witness windows using a bounded interpreter for the two public
-- paperfolding recurrences, not the definition of the sequence in ATLAS.
private def toeplitzBit : ℕ → ℕ → Bool
  | 0, _ => false
  | d + 1, i => if i % 2 = 0 then decide (i / 2 % 2 = 1) else toeplitzBit d (i / 2)

private theorem letter_eq_toeplitzBit (d i : ℕ) (h : i < 2 ^ d) : letter i = toeplitzBit d i := by
  induction d generalizing i with
  | zero =>
    have hi : i = 0 := by simpa using h
    subst i
    simpa [toeplitzBit] using paperfoldingSeq_even 0
  | succ d ih =>
    rw [toeplitzBit]
    obtain ⟨j, rfl | rfl⟩ : ∃ j, i = 2 * j ∨ i = 2 * j + 1 := ⟨i / 2, by omega⟩
    · simp [paperfoldingSeq_even]
    · have hj : j < 2 ^ d := by rw [pow_succ] at h; omega
      simp [paperfoldingSeq_odd, ih _ hj, show (2 * j + 1) / 2 = j by omega]

private theorem evalWindow (n i : ℕ) (hi : i + n ≤ 32) :
    windowSignature n i = signature ((List.range' i n).map (toeplitzBit 5)) := by
  unfold windowSignature
  congr 1
  apply List.map_congr_left
  intro j hj
  have hj' := (List.mem_range'_1.mp hj).2
  exact letter_eq_toeplitzBit 5 j (by omega)

private theorem threeRange : Set.range (windowSignature 3) = (pairsThree : Set (ℕ × ℕ)) := by
  ext p
  constructor
  · rintro ⟨i, rfl⟩
    exact upperThree i
  · intro hp
    simp only [Finset.mem_coe, pairsThree, Finset.mem_insert, Finset.mem_singleton] at hp
    rcases hp with rfl | rfl | rfl | rfl | rfl
    · exact ⟨21, by rw [evalWindow _ _ (by decide)]; decide +kernel⟩
    · exact ⟨7, by rw [evalWindow _ _ (by decide)]; decide +kernel⟩
    · exact ⟨0, by rw [evalWindow _ _ (by decide)]; decide +kernel⟩
    · exact ⟨11, by rw [evalWindow _ _ (by decide)]; decide +kernel⟩
    · exact ⟨1, by rw [evalWindow _ _ (by decide)]; decide +kernel⟩

private theorem sevenRange : Set.range (windowSignature 7) = (pairsSeven : Set (ℕ × ℕ)) := by
  ext p
  constructor
  · rintro ⟨i, rfl⟩
    exact upperSeven i
  · intro hp
    simp only [Finset.mem_coe, pairsSeven, Finset.mem_insert, Finset.mem_singleton] at hp
    rcases hp with rfl | rfl | rfl | rfl | rfl
    · exact ⟨5, by rw [evalWindow _ _ (by decide)]; decide +kernel⟩
    · exact ⟨3, by rw [evalWindow _ _ (by decide)]; decide +kernel⟩
    · exact ⟨0, by rw [evalWindow _ _ (by decide)]; decide +kernel⟩
    · exact ⟨23, by rw [evalWindow _ _ (by decide)]; decide +kernel⟩
    · exact ⟨1, by rw [evalWindow _ _ (by decide)]; decide +kernel⟩

example : rhoAbRed paperfoldingSeq 3 = 5 := by
  rw [rhoAbRed_eq_ncard_range]
  simp_rw [redWord_factorList_eq_destutter]
  change (Set.range (windowSignature 3)).ncard = 5
  rw [threeRange, Set.ncard_coe_finset]
  decide +kernel

example : rhoAbRed paperfoldingSeq 7 = 5 := by
  rw [rhoAbRed_eq_ncard_range]
  simp_rw [redWord_factorList_eq_destutter]
  change (Set.range (windowSignature 7)).ncard = 5
  rw [sevenRange, Set.ncard_coe_finset]
  decide +kernel

example : rhoAbRed paperfoldingSeq 11 = 5 :=
  rhoAbRed_paperfolding_mod_four_three 11 (by decide)
