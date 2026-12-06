/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import CSLibExt.Complexity.NPComplete.KAnonymityDefs

namespace MetaMathlibExt.Complexity.NPComplete.KAnonymity

open MetaMathlibExt.BitstringEncoding (bitDecode bitDecode_bitEncode bitEncode)

/-- The decision problem accepts an encoded instance exactly when it is well formed and feasible. -/
private theorem dec_bitEncode (i : KAnonymityInstance) :
    kAnonymityDec (bitEncode i) = true ↔ WellFormed i ∧ KAnonymityFeasible i := by
  simp [kAnonymityDec, bitDecode_bitEncode]

/-- Two one-column rows `0` and `1`, anonymity `2`, suppression budget `B`. -/
private abbrev two (B : ℕ) : KAnonymityInstance := (1, [[0], [1]], 2, B)

/-- `suppressed` hides a suppressed cell as `none` and reads the others. -/
example : suppressed (two 2) (fun _ _ => false) ⟨1, by decide⟩ ⟨0, by decide⟩ = some 1 ∧
    suppressed (two 2) (fun _ _ => true) ⟨1, by decide⟩ ⟨0, by decide⟩ = none := by
  decide

/-- Suppressing both cells makes the two rows equal, a class of size `2`. -/
example : kAnonymityDec (bitEncode (two 2)) = true :=
  (dec_bitEncode _).2 ⟨by unfold WellFormed; decide, fun _ _ => true, by decide, by decide⟩

/-- With one suppression the rows still differ, so some class has size `1`. -/
example : WellFormed (two 1) ∧ kAnonymityDec (bitEncode (two 1)) = false := by
  have h : ¬ KAnonymityFeasible (two 1) := by
    unfold KAnonymityFeasible suppressed; decide
  exact ⟨by unfold WellFormed; decide, by simp [kAnonymityDec, bitDecode_bitEncode, h]⟩

/-- Equal rows are already `2`-anonymous, but well-formedness forbids repeated rows. -/
example : KAnonymityFeasible ((1, [[0], [0]], 2, 0) : KAnonymityInstance) ∧
    kAnonymityDec (bitEncode ((1, [[0], [0]], 2, 0) : KAnonymityInstance)) = false := by
  have hw : ¬ WellFormed ((1, [[0], [0]], 2, 0) : KAnonymityInstance) := by
    unfold WellFormed; decide
  exact ⟨⟨fun _ _ => false, by decide, by decide⟩,
    by simp [kAnonymityDec, bitDecode_bitEncode, hw]⟩

/-- Malformed: a row of the wrong length. -/
example : ¬ WellFormed ((2, [[0], [1, 2]], 1, 0) : KAnonymityInstance) := by
  unfold WellFormed; decide

/-- A lone continuation bit is a truncated instance encoding. -/
example : kAnonymityDec [true] = false := by
  have h : bitDecode (α := KAnonymityInstance) [true] = none := rfl
  simp [kAnonymityDec, h]

end MetaMathlibExt.Complexity.NPComplete.KAnonymity
