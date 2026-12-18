/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import CSLibExt.Complexity.NPComplete.ConsistentTwoTermDNFMemNP

/-!
# CONSISTENT 2-TERM DNF NP membership tests

The tests decide an instance that needs both terms (exclusive or on two variables), instances
with no positive example, among them one with a huge number of variables, an instance whose
positive and negative examples coincide, a malformed instance and an undecodable bit string, and
they extract the verifier that NP membership provides.
-/

namespace CSLibExtTest.Complexity.NPComplete.ConsistentTwoTermDNFMemNP

open MetaMathlibExt.BitstringEncoding
open MetaMathlibExt.Complexity.NPComplete.ConsistentTwoTermDNF
open MetaMathlibExt.Complexity.KeyTheorems.KarpLuby (dnfSat)

-- Exclusive or: positive examples `(1, 0)` and `(0, 1)`, negative examples `(0, 0)` and `(1, 1)`.
private def xorInstance : ConsistentTwoTermDNFInstance :=
  (2, [[true, false], [false, true]], [[false, false], [true, true]])

-- `x₀ ¬x₁ ∨ ¬x₀ x₁` separates them, with both of its terms.
private theorem xor_accepted : consistentTwoTermDNFDec (bitEncode xorInstance) = true := by
  classical
  simp only [consistentTwoTermDNFDec, bitDecode_bitEncode, decide_eq_true_eq]
  refine ⟨by unfold WellFormed xorInstance; decide,
    [[(0, true), (1, false)], [(0, false), (1, true)]], by decide, by unfold xorInstance; decide,
    ?_, ?_⟩
  · unfold xorInstance dnfSat assignment; decide
  · unfold xorInstance dnfSat assignment; decide

-- Its first term alone is false on the positive example `(0, 1)`.
example : ¬ dnfSat (assignment [false, true]) [[(0, true), (1, false)]] := by
  unfold dnfSat assignment; decide

-- With no positive example, the empty formula is consistent, however many variables there are.
example : consistentTwoTermDNFDec
    (bitEncode ((2, [], [[true, false]]) : ConsistentTwoTermDNFInstance)) = true := by
  classical
  simp only [consistentTwoTermDNFDec, bitDecode_bitEncode, decide_eq_true_eq]
  refine ⟨by unfold WellFormed; decide, [], by decide, by simp, by simp, ?_⟩
  simp [dnfSat]

example : consistentTwoTermDNFDec
    (bitEncode ((10 ^ 100, [], []) : ConsistentTwoTermDNFInstance)) = true := by
  classical
  simp only [consistentTwoTermDNFDec, bitDecode_bitEncode, decide_eq_true_eq]
  exact ⟨by simp [WellFormed], [], by decide, by simp, by simp, by simp⟩

-- The same vector cannot be both a positive and a negative example.
private def clash : ConsistentTwoTermDNFInstance := (1, [[true]], [[true]])

private theorem clash_rejected : consistentTwoTermDNFDec (bitEncode clash) = false := by
  classical
  simp only [consistentTwoTermDNFDec, bitDecode_bitEncode, decide_eq_false_iff_not]
  rintro ⟨-, φ, -, -, hpos, hneg⟩
  exact hneg [true] (by simp [clash]) (hpos [true] (by simp [clash]))

-- An example of the wrong length makes the instance malformed.
example : consistentTwoTermDNFDec
    (bitEncode ((1, [[true, true]], [[false]]) : ConsistentTwoTermDNFInstance)) = false := by
  classical
  simp [consistentTwoTermDNFDec, WellFormed]

example : consistentTwoTermDNFDec [true] = false := by
  have hd : bitDecode (α := ConsistentTwoTermDNFInstance) [true] = none := rfl
  simp [consistentTwoTermDNFDec, hd]

example : ∃ (p : Polynomial ℕ) (R : List Bool × List Bool → Bool),
    MetaMathlibExt.ComplexityTheory.IsPolyTime R ∧
    (∃ w : List Bool, w.length ≤ p.eval (bitEncode xorInstance).length ∧
      R (bitEncode xorInstance, w) = true) ∧
    (∀ w : List Bool, w.length ≤ p.eval (bitEncode clash).length →
      R (bitEncode clash, w) = false) := by
  obtain ⟨p, R, hR, h⟩ := consistentTwoTermDNF_mem_NP
  refine ⟨p, R, hR, (h _).mp xor_accepted, fun w hw => ?_⟩
  cases hr : R (bitEncode clash, w) with
  | false => rfl
  | true =>
    have ha := (h _).mpr ⟨w, hw, hr⟩
    rw [clash_rejected] at ha
    contradiction

end CSLibExtTest.Complexity.NPComplete.ConsistentTwoTermDNFMemNP
