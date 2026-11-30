/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import CSLibExt.Complexity.NPComplete.WordHomomorphismDefs

namespace MetaMathlibExt.Complexity.NPComplete.WordHomomorphism

open MetaMathlibExt.BitstringEncoding (bitDecode bitDecode_bitEncode bitEncode)

/-- The decision problem accepts the encoding of an instance exactly when the instance is well
formed and feasible. -/
example (i : WordHomomorphismInstance) :
    wordHomomorphismDec (bitEncode i) = true ↔ WellFormed i ∧ WordHomomorphismFeasible i := by
  simp [wordHomomorphismDec, bitDecode_bitEncode]

private theorem rejects_undecodable (bits : List Bool)
    (h : bitDecode (α := WordHomomorphismInstance) bits = none) :
    wordHomomorphismDec bits = false := by
  simp [wordHomomorphismDec, h]

/-- A lone continuation bit is a truncated instance encoding. -/
example : wordHomomorphismDec [true] = false :=
  rejects_undecodable [true] rfl

private theorem rejects_malformed (i : WordHomomorphismInstance)
    (h : ¬ WellFormed i) :
    wordHomomorphismDec (bitEncode i) = false := by
  simp [wordHomomorphismDec, bitDecode_bitEncode, h]

/-- The target word cannot contain a letter outside the target alphabet. -/
example :
    wordHomomorphismDec (bitEncode ((1, [0], 1, [1]) : WordHomomorphismInstance)) = false := by
  apply rejects_malformed _
  unfold WellFormed
  decide

/-- `u = aa` maps onto `w = 00` under the homomorphism `h a = 0`. -/
example : WordHomomorphismFeasible (1, [0, 0], 1, [0, 0]) := by
  refine ⟨fun _ => [0], fun _ => List.cons_ne_nil _ _, fun _ _ b hb => ?_, rfl⟩
  rw [List.mem_singleton] at hb
  subst hb
  decide

/-- A well-formed instance: `u = ab` over two letters and `w = 0`. -/
example : WellFormed (2, [0, 1], 1, [0]) := by
  unfold WellFormed
  decide

/-- `u = ab` has no nonerasing image of length one, since each letter image is nonempty. -/
example : ¬ WordHomomorphismFeasible (2, [0, 1], 1, [0]) := by
  rintro ⟨h, hne, -, heq⟩
  have hlen := congrArg List.length heq
  simp only [MetaMathlibExt.morphExtend, List.flatMap_cons, List.flatMap_nil, List.append_nil,
    List.length_append, List.length_singleton] at hlen
  have h0 := List.length_pos_of_ne_nil (hne 0)
  have h1 := List.length_pos_of_ne_nil (hne 1)
  omega

end MetaMathlibExt.Complexity.NPComplete.WordHomomorphism
