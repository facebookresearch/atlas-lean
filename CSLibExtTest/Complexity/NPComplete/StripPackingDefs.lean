/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import CSLibExt.Complexity.NPComplete.StripPackingDefs

namespace MetaMathlibExt.Complexity.NPComplete.StripPacking

open MetaMathlibExt.BitstringEncoding (bitDecode bitDecode_bitEncode bitEncode)

/-- On a decoded instance the decision problem is well-formedness and feasibility. -/
example (i : StripPackingInstance) :
    stripPackingDec (bitEncode i) = true ↔ WellFormed i ∧ StripPackingFeasible i := by
  simp [stripPackingDec, bitDecode_bitEncode]

/-- Two unit squares side by side fill the `2 × 1` strip: accepted. -/
example : stripPackingDec (bitEncode (([(1, 1), (1, 1)], 2, 1) : StripPackingInstance)) = true := by
  have hw : WellFormed (([(1, 1), (1, 1)], 2, 1) : StripPackingInstance) := by
    unfold WellFormed; decide
  have hf : StripPackingFeasible ([(1, 1), (1, 1)], 2, 1) :=
    ⟨[(0, 0), (1, 0)], rfl, by decide, by decide⟩
  simp [stripPackingDec, bitDecode_bitEncode, hw, hf]

/-- Two unit squares do not fit in a `1 × 1` strip: both must sit at `(0, 0)`, and then no line
separates them. -/
private theorem two_in_one_infeasible : ¬ StripPackingFeasible ([(1, 1), (1, 1)], 1, 1) := by
  rintro ⟨p, hlen, hin, hsep⟩
  have h0 := hin 0 (by decide)
  have h1 := hin 1 (by decide)
  have h01 := hsep 0 (by decide) 1 (by decide) (by decide)
  simp only [List.getD_cons_zero, List.getD_cons_succ] at h0 h1 h01
  omega

/-- The decision problem rejects the well-formed instance of two unit squares in a `1 × 1`
strip. -/
example : WellFormed (([(1, 1), (1, 1)], 1, 1) : StripPackingInstance) ∧
    stripPackingDec (bitEncode (([(1, 1), (1, 1)], 1, 1) : StripPackingInstance)) = false :=
  ⟨by unfold WellFormed; decide,
    by simp [stripPackingDec, bitDecode_bitEncode, two_in_one_infeasible]⟩

/-- Rectangles are not rotated: a `2 × 1` rectangle does not fit in a `1 × 2` strip. -/
example : ¬ StripPackingFeasible ([(2, 1)], 1, 2) := by
  rintro ⟨p, -, hin, -⟩
  have h0 := hin 0 (by decide)
  simp only [List.getD_cons_zero] at h0
  omega

/-- A zero-width rectangle is malformed, although it then fits beside any other. -/
example : StripPackingFeasible ([(0, 1), (1, 1)], 1, 1) ∧
    ¬ WellFormed (([(0, 1), (1, 1)], 1, 1) : StripPackingInstance) :=
  ⟨⟨[(0, 0), (0, 0)], rfl, by decide, by decide⟩, by unfold WellFormed; decide⟩

/-- A lone continuation bit is a truncated instance encoding. -/
example : stripPackingDec [true] = false := by
  have h : bitDecode (α := StripPackingInstance) [true] = none := rfl
  simp [stripPackingDec, h]

end MetaMathlibExt.Complexity.NPComplete.StripPacking
