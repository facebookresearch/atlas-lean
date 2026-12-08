/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import CSLibExt.Complexity.NPComplete.DistinguishingStringSelectionDefs

namespace MetaMathlibExt.Complexity.NPComplete.DistinguishingStringSelection

open MetaMathlibExt.BitstringEncoding (bitDecode bitDecode_bitEncode bitEncode)

/-- The decision problem accepts an encoded instance exactly when it is well formed and feasible. -/
private theorem dec_bitEncode (i : DistinguishingStringSelectionInstance) :
    distinguishingStringSelectionDec (bitEncode i) = true ↔ WellFormed i ∧ DistinguishingStringSelectionFeasible i := by
  simp [distinguishingStringSelectionDec, bitDecode_bitEncode]

/-- Bad string `0`, good string `1`, length `1` over `{0, 1}`, thresholds `0` and `1`. -/
private abbrev yes1 : DistinguishingStringSelectionInstance := (2, 1, [[0]], [[1]], 0, 1)

/-- The same string `0` bad and good, thresholds `0` and `1`. -/
private abbrev clash : DistinguishingStringSelectionInstance := (2, 1, [[0]], [[0]], 0, 1)

/-- The string `0` matches the bad string and differs from the good one. -/
private theorem yes1_feasible : DistinguishingStringSelectionFeasible yes1 :=
  ⟨[0], by unfold IsWord; decide, fun s hs => by simp at hs; subst hs; decide,
    fun s hs => by simp at hs; subst hs; decide⟩

/-- A string at distance `0` from `0` cannot be at distance `1` from `0`. -/
private theorem clash_not_feasible : ¬ DistinguishingStringSelectionFeasible clash := by
  rintro ⟨t, -, hb, hg⟩
  have h1 := hb [0] (by simp)
  have h2 := hg [0] (by simp)
  change _ ≤ 0 at h1
  change 1 ≤ _ at h2
  omega

/-- The decision problem accepts `yes1`. -/
example : distinguishingStringSelectionDec (bitEncode yes1) = true :=
  (dec_bitEncode _).2 ⟨by unfold WellFormed IsWord; decide, yes1_feasible⟩

/-- It rejects one string that is both bad and good, a well-formed instance. -/
example : WellFormed clash ∧ distinguishingStringSelectionDec (bitEncode clash) = false :=
  ⟨by unfold WellFormed IsWord; decide, by
    simp [distinguishingStringSelectionDec, bitDecode_bitEncode, clash_not_feasible]⟩

/-- `asWord` compares only the first `L` positions: the bad string `05` reads as `0` at length
`1`, so `t = 0` is feasible, and only well formedness rejects the long string. -/
example : DistinguishingStringSelectionFeasible
      ((2, 1, [[0, 5]], [], 0, 0) : DistinguishingStringSelectionInstance) ∧
    distinguishingStringSelectionDec
      (bitEncode ((2, 1, [[0, 5]], [], 0, 0) : DistinguishingStringSelectionInstance)) =
        false := by
  have hw : ¬ WellFormed ((2, 1, [[0, 5]], [], 0, 0) : DistinguishingStringSelectionInstance) := by
    unfold WellFormed IsWord; decide
  exact ⟨⟨[0], by unfold IsWord; decide, fun s hs => by simp at hs; subst hs; decide, by simp⟩, by
    simp [distinguishingStringSelectionDec, bitDecode_bitEncode, hw]⟩

/-- Malformed: a good string with a symbol outside the alphabet. -/
example : ¬ WellFormed ((2, 1, [], [[2]], 0, 1) : DistinguishingStringSelectionInstance) := by
  unfold WellFormed IsWord; decide

/-- A lone continuation bit is a truncated instance encoding. -/
example : distinguishingStringSelectionDec [true] = false := by
  have h : bitDecode (α := DistinguishingStringSelectionInstance) [true] = none := rfl
  simp [distinguishingStringSelectionDec, h]

end MetaMathlibExt.Complexity.NPComplete.DistinguishingStringSelection
