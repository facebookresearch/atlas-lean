/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import CSLibExt.Complexity.NPComplete.AllenIntervalAlgebraSatisfiabilityDefs
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Linarith

namespace MetaMathlibExt.Complexity.NPComplete.AllenIntervalAlgebraSatisfiability

open MetaMathlibExt.BitstringEncoding (bitDecode bitDecode_bitEncode bitEncode)

private theorem accepts_encoding (i : AllenIntervalAlgebraSatisfiabilityInstance) :
    allenIntervalAlgebraSatisfiabilityDec (bitEncode i) = true ↔
      WellFormed i ∧ AllenIntervalAlgebraSatisfiabilityFeasible i := by
  simp [allenIntervalAlgebraSatisfiabilityDec, bitDecode_bitEncode]

private theorem rejects_malformed (i : AllenIntervalAlgebraSatisfiabilityInstance)
    (h : ¬ WellFormed i) : allenIntervalAlgebraSatisfiabilityDec (bitEncode i) = false := by
  simp [allenIntervalAlgebraSatisfiabilityDec, bitDecode_bitEncode, h]

/-- A lone continuation bit is a truncated instance encoding, which is rejected. -/
example : allenIntervalAlgebraSatisfiabilityDec [true] = false := by
  have h : bitDecode (α := AllenIntervalAlgebraSatisfiabilityInstance) [true] = none := rfl
  simp [allenIntervalAlgebraSatisfiabilityDec, h]

/-- The thirteen relation codes, pinned on sample intervals: `0` before, `2` meets, `8` during,
`12` equals. -/
example : simpleRel 0 (0, 1) (2, 3) := by norm_num [simpleRel]

example : simpleRel 2 (0, 1) (1, 2) := by norm_num [simpleRel]

example : simpleRel 8 (1, 2) (0, 3) := by norm_num [simpleRel]

example : simpleRel 12 (0, 1) (0, 1) := by norm_num [simpleRel]

/-- `1` is the converse of `0`: `[2, 3]` is after `[0, 1]`. -/
example : simpleRel 1 (2, 3) (0, 1) := by norm_num [simpleRel]

/-- Codes from `13` on name no relation. -/
example (a b : ℝ × ℝ) : ¬ simpleRel 13 a b := by simp [simpleRel]

/-- Two intervals, the first before the second, is satisfiable: `[0, 1]` before `[3, 4]`. -/
example : allenIntervalAlgebraSatisfiabilityDec (bitEncode (2, [(0, 1, [0])])) = true := by
  refine (accepts_encoding _).2 ⟨by unfold WellFormed; decide, fun k => (3 * k, 3 * k + 1), ?_, ?_⟩
  · intro k _
    simp
  · intro c hc
    simp only [List.mem_singleton] at hc
    subst hc
    exact ⟨0, by simp, by norm_num [simpleRel]⟩

/-- An interval of positive length is not before itself. -/
example : ¬ AllenIntervalAlgebraSatisfiabilityFeasible (1, [(0, 0, [0])]) := by
  rintro ⟨I, hpos, h⟩
  obtain ⟨r, hr, hrel⟩ := h (0, 0, [0]) (by simp)
  simp only [List.mem_singleton] at hr
  subst hr
  have := hpos 0 (by norm_num)
  simp only [simpleRel] at hrel
  linarith

/-- The relation code `13` is malformed, so the instance is rejected. -/
example : allenIntervalAlgebraSatisfiabilityDec (bitEncode (2, [(0, 1, [13])])) = false :=
  rejects_malformed _ (by unfold WellFormed; decide)

end MetaMathlibExt.Complexity.NPComplete.AllenIntervalAlgebraSatisfiability
