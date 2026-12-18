/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import CSLibExt.Complexity.NPComplete.MatrixDominationMemNP

/-!
# MATRIX DOMINATION NP membership tests

The tests decide the `2 × 2` identity matrix with the bounds `2` (accepted: both diagonal
entries) and `1` (rejected: one entry cannot dominate both), and a zero matrix, which the empty
set dominates; and they extract the verifier that NP membership provides, which accepts a short
certificate on the first instance and none on the second.
-/

namespace CSLibExtTest.Complexity.NPComplete.MatrixDominationMemNP

open MetaMathlibExt.BitstringEncoding
open MetaMathlibExt.Complexity.NPComplete.MatrixDomination

-- The `2 × 2` identity matrix with the bounds `2` and `1`.
private abbrev idTwoBoundTwo : MatrixDominationInstance := (2, [[true, false], [false, true]], 2)

private abbrev idTwoBoundOne : MatrixDominationInstance := (2, [[true, false], [false, true]], 1)

-- The non-zero entries of the identity matrix are its diagonal.
private theorem idTwo_entry (K r c : ℕ) :
    Entry ((2, [[true, false], [false, true]], K) : MatrixDominationInstance) r c ↔
      (r = 0 ∧ c = 0) ∨ (r = 1 ∧ c = 1) := by
  rcases r with _ | _ | r <;> rcases c with _ | _ | c <;> simp [Entry]

private theorem idTwoBoundTwo_accepted : matrixDominationDec (bitEncode idTwoBoundTwo) = true := by
  classical
  simp only [matrixDominationDec, bitDecode_bitEncode, decide_eq_true_eq]
  refine ⟨by unfold WellFormed; decide, {(0, 0), (1, 1)}, by simp, fun p hp => ?_,
    fun r c h => ?_⟩
  · simp only [Finset.mem_insert, Finset.mem_singleton] at hp
    rcases hp with rfl | rfl <;> simp [Entry]
  · rcases (idTwo_entry 2 r c).1 h with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · exact ⟨(0, 0), by simp, Or.inl rfl⟩
    · exact ⟨(1, 1), by simp, Or.inl rfl⟩

private theorem idTwoBoundOne_rejected :
    matrixDominationDec (bitEncode idTwoBoundOne) = false := by
  classical
  simp only [matrixDominationDec, bitDecode_bitEncode, decide_eq_false_iff_not]
  rintro ⟨-, C, hC, hent, hdom⟩
  obtain ⟨p, hp, hp0⟩ := hdom 0 0 ((idTwo_entry 1 0 0).2 (Or.inl ⟨rfl, rfl⟩))
  obtain ⟨q, hq, hq1⟩ := hdom 1 1 ((idTwo_entry 1 1 1).2 (Or.inr ⟨rfl, rfl⟩))
  have hpq : p = q := Finset.card_le_one.1 hC p hp q hq
  subst hpq
  have := (idTwo_entry 1 _ _).1 (hent p hp)
  omega

-- The `1 × 1` zero matrix with the bound `1`: the empty set dominates every non-zero entry.
example : matrixDominationDec
    (bitEncode ((1, [[false]], 1) : MatrixDominationInstance)) = true := by
  classical
  simp only [matrixDominationDec, bitDecode_bitEncode, decide_eq_true_eq]
  refine ⟨by unfold WellFormed; decide, ∅, by simp, by simp, fun r c h => ?_⟩
  rcases r with _ | r <;> rcases c with _ | c <;> simp [Entry] at h

-- The verifier of NP membership accepts a short certificate on the first instance and rejects
-- every short certificate on the second.
example : ∃ (p : Polynomial ℕ) (R : List Bool × List Bool → Bool),
    MetaMathlibExt.ComplexityTheory.IsPolyTime R ∧
    (∃ w : List Bool, w.length ≤ p.eval (bitEncode idTwoBoundTwo).length ∧
      R (bitEncode idTwoBoundTwo, w) = true) ∧
    (∀ w : List Bool, w.length ≤ p.eval (bitEncode idTwoBoundOne).length →
      R (bitEncode idTwoBoundOne, w) = false) := by
  obtain ⟨p, R, hR, h⟩ := matrixDomination_mem_NP
  refine ⟨p, R, hR, (h _).mp idTwoBoundTwo_accepted, fun w hw => ?_⟩
  cases hr : R (bitEncode idTwoBoundOne, w) with
  | false => rfl
  | true =>
    have ha := (h _).mpr ⟨w, hw, hr⟩
    rw [idTwoBoundOne_rejected] at ha
    contradiction

end CSLibExtTest.Complexity.NPComplete.MatrixDominationMemNP
