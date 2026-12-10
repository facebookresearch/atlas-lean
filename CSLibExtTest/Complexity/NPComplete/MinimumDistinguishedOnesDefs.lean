/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import CSLibExt.Complexity.NPComplete.MinimumDistinguishedOnesDefs

namespace MetaMathlibExt.Complexity.NPComplete.MinimumDistinguishedOnes

open MetaMathlibExt.BitstringEncoding (bitDecode bitDecode_bitEncode bitEncode)

/-- The decision problem accepts an encoded instance exactly when it is well formed and feasible. -/
private theorem dec_bitEncode (i : MinimumDistinguishedOnesInstance) :
    minimumDistinguishedOnesDec (bitEncode i) = true ↔
      WellFormed i ∧ MinimumDistinguishedOnesFeasible i := by
  simp [minimumDistinguishedOnesDec, bitDecode_bitEncode]

/-- The instance type. -/
private abbrev Inst : Type := MinimumDistinguishedOnesInstance

/-- The clause `x₀` with `Z = {x₀}` forces one distinguished one: accepted with `K = 1`. -/
example : minimumDistinguishedOnesDec (bitEncode ((1, [0], [[(0, true)]], 1) : Inst)) = true :=
  (dec_bitEncode _).2 ⟨by unfold WellFormed; decide, [true], rfl, by simp, by decide⟩

/-- The clause `x₀` forces the distinguished variable true, so `K = 0` is out of reach. -/
private theorem forced_true : ¬ MinimumDistinguishedOnesFeasible ((1, [0], [[(0, true)]], 0)) := by
  rintro ⟨assign, hl, hs, hk⟩
  rcases assign with _ | ⟨b, _ | ⟨c, t⟩⟩ <;> simp at hl
  simp at hs
  simp [hs] at hk

/-- The decision problem rejects the well-formed instance with `K = 0`. -/
example : WellFormed ((1, [0], [[(0, true)]], 0) : Inst) ∧
    minimumDistinguishedOnesDec (bitEncode ((1, [0], [[(0, true)]], 0) : Inst)) = false := by
  refine ⟨by unfold WellFormed; decide, ?_⟩
  cases h : minimumDistinguishedOnesDec (bitEncode ((1, [0], [[(0, true)]], 0) : Inst))
  · rfl
  · exact absurd ((dec_bitEncode _).1 h).2 forced_true

/-- Ones outside `Z` are free: with `Z = {x₁}`, the clause `x₀` costs nothing. -/
example : MinimumDistinguishedOnesFeasible ((2, [1], [[(0, true)]], 0)) :=
  ⟨[true, false], rfl, by simp, by decide⟩

/-- `Z` listing a variable twice is malformed. -/
example : ¬ WellFormed ((1, [0, 0], [[(0, true)]], 2) : Inst) := by unfold WellFormed; decide

/-- A distinguished variable outside the variables is malformed, although it is never set. -/
example : MinimumDistinguishedOnesFeasible ((1, [5], [[(0, true)]], 0)) ∧
    ¬ WellFormed ((1, [5], [[(0, true)]], 0) : Inst) :=
  ⟨⟨[true], rfl, by simp, by decide⟩, by unfold WellFormed; decide⟩

/-- A lone continuation bit is a truncated instance encoding. -/
example : minimumDistinguishedOnesDec [true] = false := by
  have h : bitDecode (α := MinimumDistinguishedOnesInstance) [true] = none := rfl
  simp [minimumDistinguishedOnesDec, h]

end MetaMathlibExt.Complexity.NPComplete.MinimumDistinguishedOnes
