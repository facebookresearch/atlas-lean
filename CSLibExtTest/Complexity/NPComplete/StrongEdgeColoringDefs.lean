/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import CSLibExt.Complexity.NPComplete.StrongEdgeColoringDefs
import Mathlib.Tactic.IntervalCases

namespace MetaMathlibExt.Complexity.NPComplete.StrongEdgeColoring

open MetaMathlibExt.BitstringEncoding (bitDecode bitDecode_bitEncode bitEncode)
open MetaMathlibExt.Complexity.NPComplete.EdgeColoring (EdgeColoringInstance WellFormed)

/-- The path `0 - 1 - 2 - 3` with `K` colors. -/
private abbrev p4 (K : ℕ) : EdgeColoringInstance := (4, [(0, 1), (1, 2), (2, 3)], K)

/-- On a decoded instance the decision problem is well-formedness and feasibility. -/
example (i : EdgeColoringInstance) :
    strongEdgeColoringDec (bitEncode i) = true ↔ WellFormed i ∧ StrongEdgeColoringFeasible i := by
  simp [strongEdgeColoringDec, bitDecode_bitEncode]

/-- The end edges `(0, 1)` and `(2, 3)` share no vertex but are joined by `(1, 2)`, so they are
`Near`. -/
example : Near [(0, 1), (1, 2), (2, 3)] (0, 1) (2, 3) := by unfold Near; decide

/-- Three colors, one per edge, strongly color the path: accepted with `K = 3`. -/
example : strongEdgeColoringDec (bitEncode (p4 3)) = true := by
  have hw : WellFormed (p4 3) := by unfold WellFormed; decide
  have hf : StrongEdgeColoringFeasible (p4 3) := by
    refine ⟨[0, 1, 2], by decide, by decide, fun a ha b hb hab _ => ?_⟩
    change a < 3 at ha
    change b < 3 at hb
    interval_cases a <;> interval_cases b <;> simp_all
  simp [strongEdgeColoringDec, bitDecode_bitEncode, hw, hf]

/-- The path is properly edge-colored with two colors, but its three edges are pairwise `Near`,
so with `K = 2` it is a well-formed no-instance. -/
example : EdgeColoring.EdgeColoringFeasible (p4 2) ∧
    strongEdgeColoringDec (bitEncode (p4 2)) = false := by
  refine ⟨⟨[0, 1, 0], by decide, by decide, by decide⟩, ?_⟩
  have hf : ¬ StrongEdgeColoringFeasible (p4 2) := by
    rintro ⟨c, hlen, hlt, hdist⟩
    have h01 := hdist 0 (by decide) 1 (by decide) (by decide) (by unfold Near; decide)
    have h02 := hdist 0 (by decide) 2 (by decide) (by decide) (by unfold Near; decide)
    have h12 := hdist 1 (by decide) 2 (by decide) (by decide) (by unfold Near; decide)
    match c, hlen, hlt with
    | [a, b, d], _, hlt =>
      have ha := hlt a (by simp)
      have hb := hlt b (by simp)
      have hd := hlt d (by simp)
      change a < 2 at ha
      change b < 2 at hb
      change d < 2 at hd
      simp at h01 h02 h12
      omega
  simp [strongEdgeColoringDec, bitDecode_bitEncode, hf]

/-- An edge listed in both directions is malformed. -/
example : ¬ WellFormed ((2, [(0, 1), (1, 0)], 2) : EdgeColoringInstance) := by
  unfold WellFormed; decide

/-- A lone continuation bit decodes to no instance and is rejected. -/
example : strongEdgeColoringDec [true] = false := by
  have h : bitDecode (α := EdgeColoringInstance) [true] = none := rfl
  simp [strongEdgeColoringDec, h]

end MetaMathlibExt.Complexity.NPComplete.StrongEdgeColoring
