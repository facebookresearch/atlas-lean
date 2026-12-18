/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import CSLibExt.Complexity.NPComplete.CommunicationComplexity.Membership

/-!
# COMMUNICATION COMPLEXITY NP membership tests

The test extracts the verifier promised by NP membership: it accepts some short certificate for a
matrix that the second player's one-bit message computes, and no short certificate for the `2 × 2`
equality matrix with `K = 1`.
-/

namespace CSLibExtTest.Complexity.NPComplete.CommunicationComplexity.Membership

open MetaMathlibExt.BitstringEncoding
open MetaMathlibExt.Complexity.NPComplete.CommunicationComplexity

private theorem accepts_encoding (i : CommunicationComplexityInstance) :
    communicationComplexityDec (bitEncode i) = true ↔
      WellFormed i ∧ CommunicationComplexityFeasible i := by
  simp [communicationComplexityDec, bitDecode_bitEncode]

/-- The matrix whose entry is `y = 0`: the second player announces whether `y = 0`. -/
private theorem column_yes : communicationComplexityDec (bitEncode
    ((2, [[true, false], [true, false]], 1) : CommunicationComplexityInstance)) = true :=
  (accepts_encoding _).2 ⟨by unfold WellFormed; decide,
    .bob (fun y => decide (y.val = 0)) (.output false) (.output true), by decide, by decide⟩

/-- No protocol of depth `1` computes the `2 × 2` equality matrix. -/
private theorem equality_no : communicationComplexityDec (bitEncode
    ((2, [[true, false], [false, true]], 1) : CommunicationComplexityInstance)) = false := by
  rw [Bool.eq_false_iff, Ne, accepts_encoding]
  rintro ⟨-, P, hd, h⟩
  have h00 := h 0 0
  have h01 := h 0 1
  have h10 := h 1 0
  have h11 := h 1 1
  rcases P with b | ⟨s, p, q⟩ | ⟨s, p, q⟩
  · cases b <;> simp_all [Protocol.eval, entry]
  · rcases p with _ | _ | _ <;> rcases q with _ | _ | _ <;>
      simp only [Protocol.depth] at hd <;> try omega
    cases hs : s 0 <;> simp_all [Protocol.eval, entry]
  · rcases p with _ | _ | _ <;> rcases q with _ | _ | _ <;>
      simp only [Protocol.depth] at hd <;> try omega
    cases hs : s 0 <;> simp_all [Protocol.eval, entry]

example : ∃ (p : Polynomial ℕ) (R : List Bool × List Bool → Bool),
    MetaMathlibExt.ComplexityTheory.IsPolyTime R ∧
    (∃ w : List Bool, w.length ≤ p.eval (bitEncode
        ((2, [[true, false], [true, false]], 1) : CommunicationComplexityInstance)).length ∧
      R (bitEncode ((2, [[true, false], [true, false]], 1) : CommunicationComplexityInstance), w) =
        true) ∧
    (∀ w : List Bool, w.length ≤ p.eval (bitEncode
        ((2, [[true, false], [false, true]], 1) : CommunicationComplexityInstance)).length →
      R (bitEncode ((2, [[true, false], [false, true]], 1) : CommunicationComplexityInstance), w) =
        false) := by
  obtain ⟨p, R, hR, h⟩ := communicationComplexity_mem_NP
  refine ⟨p, R, hR, (h _).mp column_yes, fun w hw => ?_⟩
  cases hr : R (bitEncode
      ((2, [[true, false], [false, true]], 1) : CommunicationComplexityInstance), w) with
  | false => rfl
  | true =>
    have ha := (h _).mpr ⟨w, hw, hr⟩
    rw [equality_no] at ha
    contradiction

end CSLibExtTest.Complexity.NPComplete.CommunicationComplexity.Membership
