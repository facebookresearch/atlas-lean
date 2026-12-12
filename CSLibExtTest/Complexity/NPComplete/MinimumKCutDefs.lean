/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import CSLibExt.Complexity.NPComplete.MinimumKCutDefs
import Mathlib.Tactic.IntervalCases

namespace MetaMathlibExt.Complexity.NPComplete.MinimumKCut

open MetaMathlibExt.BitstringEncoding (bitDecode bitDecode_bitEncode bitEncode)

/-- On a decoded instance the decision problem is well-formedness and feasibility. -/
example (i : MinimumKCutInstance) :
    minimumKCutDec (bitEncode i) = true ↔ WellFormed i ∧ MinimumKCutFeasible i := by
  simp [minimumKCutDec, bitDecode_bitEncode]

/-- The cut weight adds the weights of the edges whose endpoints get different parts. -/
example : cutWeight [(0, 1, 3), (1, 2, 4)] (fun v => if v = 2 then 1 else 0) = 4 := by decide

/-- The edge `0 - 1` of weight `1`, split into `k` parts with bound `K`. -/
private abbrev edge (k K : ℕ) : MinimumKCutInstance := (2, [(0, 1, 1)], k, K)

/-- Two parts on two vertices: each vertex is a part, and the edge of weight `1` is cut. -/
example : minimumKCutDec (bitEncode (edge 2 1)) = true := by
  have hw : WellFormed (edge 2 1) := by unfold WellFormed; decide
  have hf : MinimumKCutFeasible (edge 2 1) := by
    refine ⟨fun v => v, fun v hv => hv, fun c hc => ⟨c, hc, rfl⟩, by decide⟩
  simp [minimumKCutDec, bitDecode_bitEncode, hw, hf]

/-- Every part must be used, so the two vertices get different parts and the edge is cut: the
well-formed bound `0` is rejected. -/
example : WellFormed (edge 2 0) ∧ minimumKCutDec (bitEncode (edge 2 0)) = false := by
  have h : ¬ MinimumKCutFeasible (edge 2 0) := by
    rintro ⟨part, hlt, hsurj, hw⟩
    have h0 := hlt 0 (by decide)
    have h1 := hlt 1 (by decide)
    change part 0 < 2 at h0
    change part 1 < 2 at h1
    have hne : part 0 ≠ part 1 := by
      intro e
      obtain ⟨v, hv, hpv⟩ := hsurj (1 - part 0) (by change _ < 2; omega)
      change v < 2 at hv
      interval_cases v <;> omega
    have : cutWeight [(0, 1, 1)] part = 1 := by simp [cutWeight, hne]
    change cutWeight [(0, 1, 1)] part ≤ 0 at hw
    omega
  exact ⟨by unfold WellFormed; decide, by simp [minimumKCutDec, bitDecode_bitEncode, h]⟩

/-- At least two parts are required: one part cuts nothing, but it is malformed. -/
example : MinimumKCutFeasible (edge 1 0) ∧ ¬ WellFormed (edge 1 0) := by
  refine ⟨⟨fun _ => 0, fun _ _ => Nat.one_pos, fun c hc => ⟨0, by decide, ?_⟩, by decide⟩,
    by unfold WellFormed; decide⟩
  change c < 1 at hc
  show 0 = c
  omega

/-- There may not be more parts than vertices: three parts on two vertices are malformed, and
indeed infeasible, since some part stays empty. -/
example : ¬ WellFormed (edge 3 5) ∧ ¬ MinimumKCutFeasible (edge 3 5) := by
  refine ⟨by unfold WellFormed; decide, fun ⟨part, _, hsurj, _⟩ => ?_⟩
  obtain ⟨a, ha, h0⟩ := hsurj 0 (by decide)
  obtain ⟨b, hb, h1⟩ := hsurj 1 (by decide)
  obtain ⟨c, hc, h2⟩ := hsurj 2 (by decide)
  change a < 2 at ha
  change b < 2 at hb
  change c < 2 at hc
  interval_cases a <;> interval_cases b <;> interval_cases c <;> omega

/-- An edge listed in both directions is malformed. -/
example : ¬ WellFormed ((2, [(0, 1, 1), (1, 0, 1)], 2, 2) : MinimumKCutInstance) := by
  unfold WellFormed; decide

/-- A lone continuation bit decodes to no instance and is rejected. -/
example : minimumKCutDec [true] = false := by
  have h : bitDecode (α := MinimumKCutInstance) [true] = none := rfl
  simp [minimumKCutDec, h]

end MetaMathlibExt.Complexity.NPComplete.MinimumKCut
