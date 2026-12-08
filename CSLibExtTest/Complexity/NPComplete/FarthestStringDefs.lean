/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import CSLibExt.Complexity.NPComplete.FarthestStringDefs

namespace MetaMathlibExt.Complexity.NPComplete.FarthestString

open MetaMathlibExt.BitstringEncoding (bitDecode bitDecode_bitEncode bitEncode)
open DistinguishingStringSelection (DistinguishingStringSelectionInstance IsWord asWord
  DistinguishingStringSelectionFeasible)

/-- The decision problem accepts an encoded instance exactly when it is well formed and feasible. -/
private theorem dec_bitEncode (i : FarthestStringInstance) :
    farthestStringDec (bitEncode i) = true ↔ WellFormed i ∧ FarthestStringFeasible i := by
  simp [farthestStringDec, bitDecode_bitEncode]

/-- The string `0` of length `1` over `{0, 1}`, distance `1`. -/
private abbrev two : FarthestStringInstance := (2, 1, [[0]], 1)

/-- The string `0` of length `1` over `{0}`, distance `1`. -/
private abbrev unary : FarthestStringInstance := (1, 1, [[0]], 1)

/-- The string `1` is at distance `1` from `0`. -/
private theorem two_feasible : FarthestStringFeasible two :=
  (farthestStringFeasible_iff _).2 ⟨[1], by unfold IsWord; decide,
    fun s hs => by simp at hs; subst hs; decide⟩

/-- Over `{0}` the only string of length `1` is `0`, at distance `0` from `0`. -/
private theorem unary_not_feasible : ¬ FarthestStringFeasible unary := by
  rw [farthestStringFeasible_iff]
  rintro ⟨t, ⟨hlen, hlt⟩, h⟩
  match t, hlen with
  | [a], _ =>
    have ha : a = 0 := by simpa using hlt a (by simp)
    subst ha
    exact absurd (h [0] (by simp)) (by decide)

/-- The decision problem accepts the string `0` over `{0, 1}` with distance `1`. -/
example : farthestStringDec (bitEncode two) = true :=
  (dec_bitEncode _).2 ⟨by
    unfold WellFormed DistinguishingStringSelection.WellFormed IsWord toDistinguishing; decide,
    two_feasible⟩

/-- It rejects the string `0` over `{0}` with distance `1`, a well-formed instance. -/
example : WellFormed unary ∧ farthestStringDec (bitEncode unary) = false :=
  ⟨by unfold WellFormed DistinguishingStringSelection.WellFormed IsWord toDistinguishing; decide,
    by simp [farthestStringDec, bitDecode_bitEncode, unary_not_feasible]⟩

/-- Each string enters through `asWord`, which truncates: `05` reads as `0` at length `1`, so
`t = 1` is far enough, and only well formedness rejects the long string. -/
example : FarthestStringFeasible ((2, 1, [[0, 5]], 1) : FarthestStringInstance) ∧
    farthestStringDec (bitEncode ((2, 1, [[0, 5]], 1) : FarthestStringInstance)) = false := by
  have hw : ¬ WellFormed ((2, 1, [[0, 5]], 1) : FarthestStringInstance) := by
    unfold WellFormed DistinguishingStringSelection.WellFormed IsWord toDistinguishing; decide
  exact ⟨(farthestStringFeasible_iff _).2 ⟨[1], by unfold IsWord; decide,
    fun s hs => by simp at hs; subst hs; decide⟩, by
    simp [farthestStringDec, bitDecode_bitEncode, hw]⟩

/-- A lone continuation bit is a truncated instance encoding. -/
example : farthestStringDec [true] = false := by
  have h : bitDecode (α := FarthestStringInstance) [true] = none := rfl
  simp [farthestStringDec, h]

end MetaMathlibExt.Complexity.NPComplete.FarthestString
