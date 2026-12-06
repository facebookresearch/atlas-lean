/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import CSLibExt.Complexity.NPComplete.MaximumDistinguishedOnesDefs

namespace MetaMathlibExt.Complexity.NPComplete.MaximumDistinguishedOnes

open MetaMathlibExt.BitstringEncoding (bitDecode bitDecode_bitEncode bitEncode)

/-- The decision problem accepts an encoded instance exactly when it is well formed and feasible. -/
private theorem dec_bitEncode (i : MaximumDistinguishedOnesInstance) :
    maximumDistinguishedOnesDec (bitEncode i) = true ↔
      WellFormed i ∧ MaximumDistinguishedOnesFeasible i := by
  simp [maximumDistinguishedOnesDec, bitDecode_bitEncode]

/-- The instance type. -/
private abbrev Inst : Type := MaximumDistinguishedOnesInstance

/-- One distinguished variable `z₀ = x₀` and the clause `z₀`: setting it true meets `K = 1`. -/
example : maximumDistinguishedOnesDec (bitEncode ((0, 1, [[(0, true)]], 1) : Inst)) = true :=
  (dec_bitEncode _).2 ⟨by unfold WellFormed; decide, [true], rfl, by simp, by decide⟩

/-- The clause `¬z₀` forces the only distinguished variable false, so `K = 1` is out of reach. -/
private theorem forced_false : ¬ MaximumDistinguishedOnesFeasible ((0, 1, [[(0, false)]], 1)) := by
  rintro ⟨assign, hl, hs, hk⟩
  rcases assign with _ | ⟨b, _ | ⟨c, t⟩⟩ <;> simp at hl
  simp at hs
  simp [hs] at hk

/-- The decision problem rejects the well-formed instance with the clause `¬z₀`. -/
example : WellFormed ((0, 1, [[(0, false)]], 1) : Inst) ∧
    maximumDistinguishedOnesDec (bitEncode ((0, 1, [[(0, false)]], 1) : Inst)) = false := by
  refine ⟨by unfold WellFormed; decide, ?_⟩
  cases h : maximumDistinguishedOnesDec (bitEncode ((0, 1, [[(0, false)]], 1) : Inst))
  · rfl
  · exact absurd ((dec_bitEncode _).1 h).2 forced_false

/-- Only `Z` counts: with `x₀` ordinary and `z₀ = x₁`, the clause `x₀` does not help. -/
example : ¬ MaximumDistinguishedOnesFeasible ((1, 1, [[(0, true)], [(1, false)]], 1)) := by
  rintro ⟨assign, hl, hs, hk⟩
  rcases assign with _ | ⟨b, _ | ⟨c, _ | ⟨d, t⟩⟩⟩ <;> simp at hl
  simp at hs
  simp [hs] at hk

/-- The bound must be positive, although `K = 0` is met by any satisfying assignment. -/
example : MaximumDistinguishedOnesFeasible ((0, 1, [[(0, false)]], 0)) ∧
    ¬ WellFormed ((0, 1, [[(0, false)]], 0) : Inst) :=
  ⟨⟨[false], rfl, by simp, by decide⟩, by unfold WellFormed; decide⟩

/-- A clause of four literals is malformed. -/
example : ¬ WellFormed ((0, 1, [[(0, true), (0, true), (0, true), (0, true)]], 1) : Inst) := by
  unfold WellFormed; decide

/-- A variable outside `X ∪ Z` is malformed. -/
example : ¬ WellFormed ((0, 1, [[(1, true)]], 1) : Inst) := by unfold WellFormed; decide

/-- A lone continuation bit is a truncated instance encoding. -/
example : maximumDistinguishedOnesDec [true] = false := by
  have h : bitDecode (α := MaximumDistinguishedOnesInstance) [true] = none := rfl
  simp [maximumDistinguishedOnesDec, h]

end MetaMathlibExt.Complexity.NPComplete.MaximumDistinguishedOnes
