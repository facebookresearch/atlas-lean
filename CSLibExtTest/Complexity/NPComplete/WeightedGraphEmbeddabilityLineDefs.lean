/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import CSLibExt.Complexity.NPComplete.WeightedGraphEmbeddabilityLineDefs
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

namespace MetaMathlibExt.Complexity.NPComplete.WeightedGraphEmbeddabilityLine

open MetaMathlibExt.BitstringEncoding (bitDecode bitDecode_bitEncode bitEncode)

/-- The decision problem accepts an encoded instance exactly when it is well formed and feasible. -/
private theorem dec_bitEncode (i : WeightedGraphEmbeddabilityLineInstance) :
    weightedGraphEmbeddabilityLineDec (bitEncode i) = true ↔ WellFormed i ∧ WeightedGraphEmbeddabilityLineFeasible i := by
  simp [weightedGraphEmbeddabilityLineDec, bitDecode_bitEncode]

/-- The edge `0 - 1` of weight `3` embeds with its ends at `0` and `3`. -/
example :
    weightedGraphEmbeddabilityLineDec
        (bitEncode ((2, [(0, 1, 3)]) : WeightedGraphEmbeddabilityLineInstance)) = true := by
  refine (dec_bitEncode _).2 ⟨by unfold WellFormed; decide, fun v => 3 * (v : ℝ), ?_⟩
  intro e he hu hv
  simp at he
  subst he
  norm_num

/-- A triangle with three edges of weight `1` does not embed on the line: two of its distances
add up to the third or differ by it. -/
example :
    WellFormed ((3, [(0, 1, 1), (1, 2, 1), (0, 2, 1)]) : WeightedGraphEmbeddabilityLineInstance) ∧
      weightedGraphEmbeddabilityLineDec (bitEncode
        ((3, [(0, 1, 1), (1, 2, 1), (0, 2, 1)]) : WeightedGraphEmbeddabilityLineInstance)) =
          false := by
  have hf : ¬ WeightedGraphEmbeddabilityLineFeasible
      ((3, [(0, 1, 1), (1, 2, 1), (0, 2, 1)]) : WeightedGraphEmbeddabilityLineInstance) := by
    rintro ⟨f, hf⟩
    have h1 := hf (0, 1, 1) (by simp) (by decide) (by decide)
    have h2 := hf (1, 2, 1) (by simp) (by decide) (by decide)
    have h3 := hf (0, 2, 1) (by simp) (by decide) (by decide)
    simp only [Nat.cast_one] at h1 h2 h3
    rcases (abs_eq (by norm_num)).1 h1 with h1 | h1 <;>
      rcases (abs_eq (by norm_num)).1 h2 with h2 | h2 <;>
        rcases (abs_eq (by norm_num)).1 h3 with h3 | h3 <;> linarith
  exact ⟨by unfold WellFormed; decide,
    by simp [weightedGraphEmbeddabilityLineDec, bitDecode_bitEncode, hf]⟩

/-- An edge of weight `0` is malformed, although placing both ends at one point embeds it. -/
example :
    WeightedGraphEmbeddabilityLineFeasible
        ((2, [(0, 1, 0)]) : WeightedGraphEmbeddabilityLineInstance) ∧
      weightedGraphEmbeddabilityLineDec
        (bitEncode ((2, [(0, 1, 0)]) : WeightedGraphEmbeddabilityLineInstance)) = false := by
  have hw : ¬ WellFormed ((2, [(0, 1, 0)]) : WeightedGraphEmbeddabilityLineInstance) := by
    unfold WellFormed; decide
  exact ⟨⟨fun _ => 0, fun e he _ _ => by simp at he; subst he; simp⟩,
    by simp [weightedGraphEmbeddabilityLineDec, bitDecode_bitEncode, hw]⟩

/-- A lone continuation bit is a truncated instance encoding. -/
example : weightedGraphEmbeddabilityLineDec [true] = false := by
  have h : bitDecode (α := WeightedGraphEmbeddabilityLineInstance) [true] = none := rfl
  simp [weightedGraphEmbeddabilityLineDec, h]

end MetaMathlibExt.Complexity.NPComplete.WeightedGraphEmbeddabilityLine
