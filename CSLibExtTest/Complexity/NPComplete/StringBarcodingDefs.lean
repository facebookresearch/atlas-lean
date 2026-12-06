/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import CSLibExt.Complexity.NPComplete.StringBarcodingDefs

namespace MetaMathlibExt.Complexity.NPComplete.StringBarcoding

open MetaMathlibExt.BitstringEncoding (bitDecode bitDecode_bitEncode bitEncode)

/-- The decision problem accepts an encoded instance exactly when it is well formed and feasible. -/
private theorem dec_bitEncode (i : StringBarcodingInstance) :
    stringBarcodingDec (bitEncode i) = true ↔ WellFormed i ∧ StringBarcodingFeasible i := by
  simp [stringBarcodingDec, bitDecode_bitEncode]

/-- The test string `0` separates `0` from `1`. -/
example : stringBarcodingDec (bitEncode ((2, [[0], [1]], 1) : StringBarcodingInstance)) = true :=
  (dec_bitEncode _).2 ⟨by unfold WellFormed; decide, {[0]}, by simp, by simp, by decide⟩

/-- Two distinct strings need at least one test string: bound `0` fails. -/
private theorem none_infeasible :
    ¬ StringBarcodingFeasible ((2, [[0], [1]], 0) : StringBarcodingInstance) := by
  rintro ⟨P, hcard, -, hsep⟩
  rw [Finset.card_eq_zero.1 (Nat.le_zero.1 hcard)] at hsep
  obtain ⟨π, hπ, -⟩ := hsep [0] (by simp) [1] (by simp) (by decide)
  simp at hπ

/-- The decision problem rejects `0`, `1` with bound `0`, a well-formed instance. -/
example : stringBarcodingDec (bitEncode ((2, [[0], [1]], 0) : StringBarcodingInstance)) =
    false := by
  cases hd : stringBarcodingDec (bitEncode ((2, [[0], [1]], 0) : StringBarcodingInstance))
  · rfl
  · exact absurd ((dec_bitEncode _).1 hd).2 none_infeasible

/-- A test string separates only when it occurs in exactly one string: the empty string occurs in
both `0` and `1`, while `0 1` occurs in `0 1` but not in `1 0`. -/
example : ([] : List ℕ) <:+: [0] ∧ ([] : List ℕ) <:+: [1] ∧
    ([0, 1] : List ℕ) <:+: [0, 1] ∧ ¬ ([0, 1] : List ℕ) <:+: [1, 0] := by decide

/-- Malformed: the string `0` listed twice. No two distinct strings need separating, so the
empty testing set works and the feasibility predicate alone accepts the instance; `WellFormed`
rejects the repetition. -/
example : StringBarcodingFeasible ((1, [[0], [0]], 0) : StringBarcodingInstance) ∧
    ¬ WellFormed ((1, [[0], [0]], 0) : StringBarcodingInstance) := by
  refine ⟨⟨∅, by simp, by simp, fun v hv w hw hne => ?_⟩, by unfold WellFormed; decide⟩
  simp only [List.mem_cons, List.not_mem_nil, or_false, or_self] at hv hw
  exact absurd (hv.trans hw.symm) hne

/-- Malformed: a symbol outside the alphabet. -/
example : ¬ WellFormed ((1, [[0], [5]], 1) : StringBarcodingInstance) := by
  unfold WellFormed; decide

/-- A lone continuation bit is a truncated instance encoding. -/
example : stringBarcodingDec [true] = false := by
  have h : bitDecode (α := StringBarcodingInstance) [true] = none := rfl
  simp [stringBarcodingDec, h]

end MetaMathlibExt.Complexity.NPComplete.StringBarcoding
