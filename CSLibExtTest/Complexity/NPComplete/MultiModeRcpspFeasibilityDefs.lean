/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import CSLibExt.Complexity.NPComplete.MultiModeRcpspFeasibilityDefs
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Tactic.IntervalCases

namespace MetaMathlibExt.Complexity.NPComplete.MultiModeRcpspFeasibility

open MetaMathlibExt.BitstringEncoding (bitDecode bitDecode_bitEncode bitEncode)

/-- Two resources; two activities, each with a mode consuming one unit of resource `0` and a
mode consuming one unit of resource `1`; availabilities `R`. -/
private abbrev twoActs (R : List ℕ) : MultiModeRcpspFeasibilityInstance :=
  (2, [[[1, 0], [0, 1]], [[1, 0], [0, 1]]], R)

/-- The decision problem accepts an encoding exactly when the instance is well formed and
feasible. -/
example (i : MultiModeRcpspFeasibilityInstance) :
    multiModeRcpspFeasibilityDec (bitEncode i) = true ↔
      WellFormed i ∧ MultiModeRcpspFeasibilityFeasible i := by
  simp [multiModeRcpspFeasibilityDec, bitDecode_bitEncode]

/-- Activity `j` in mode `j`: each resource is used once, within availability `1`. -/
private theorem twoActs_feasible : MultiModeRcpspFeasibilityFeasible (twoActs [1, 1]) :=
  ⟨fun j => j.1, by decide, by decide⟩

/-- Every mode consumes one unit, so the two activities need two units in total, and the
availabilities `1` and `0` give one. -/
private theorem twoActs_infeasible :
    ¬ MultiModeRcpspFeasibilityFeasible (twoActs [1, 0]) := by
  rintro ⟨μ, hμ, hR⟩
  have h0 := hR 0 (by decide)
  have h1 := hR 1 (by decide)
  change ∑ j : Fin 2, _ ≤ _ at h0 h1
  rw [Fin.sum_univ_two] at h0 h1
  have a := hμ 0
  have b := hμ 1
  change μ 0 < 2 at a
  change μ 1 < 2 at b
  generalize μ 0 = x at *
  generalize μ 1 = y at *
  interval_cases x <;> interval_cases y <;> revert h0 h1 <;> decide

/-- A mode index must name a mode: an activity without modes admits no assignment. -/
example : ¬ MultiModeRcpspFeasibilityFeasible (2, [[]], [0, 0]) :=
  fun ⟨μ, hμ, _⟩ => absurd (hμ ⟨0, by decide⟩) (by simp)

/-- The decision problem accepts the encoding of `twoActs [1, 1]`. -/
example : multiModeRcpspFeasibilityDec (bitEncode (twoActs [1, 1])) = true := by
  have hw : WellFormed (twoActs [1, 1]) := by unfold WellFormed; decide
  simp [multiModeRcpspFeasibilityDec, bitDecode_bitEncode, hw, twoActs_feasible]

/-- It rejects the encoding of the well-formed instance `twoActs [1, 0]`. -/
example : WellFormed (twoActs [1, 0]) ∧
    multiModeRcpspFeasibilityDec (bitEncode (twoActs [1, 0])) = false := by
  refine ⟨by unfold WellFormed; decide, ?_⟩
  simp [multiModeRcpspFeasibilityDec, bitDecode_bitEncode, twoActs_infeasible]

/-- Malformed but feasible: a mode listing one consumption for two resources reads `0` for the
missing one (`List.getD`), so availability `0` suffices; the decision problem rejects the
instance only through `WellFormed`. -/
example : MultiModeRcpspFeasibilityFeasible (2, [[[1]]], [1, 0]) ∧
    multiModeRcpspFeasibilityDec
      (bitEncode ((2, [[[1]]], [1, 0]) : MultiModeRcpspFeasibilityInstance)) = false := by
  have hw : ¬ WellFormed ((2, [[[1]]], [1, 0]) : MultiModeRcpspFeasibilityInstance) := by
    unfold WellFormed; decide
  exact ⟨⟨fun _ => 0, by decide, by decide⟩,
    by simp [multiModeRcpspFeasibilityDec, bitDecode_bitEncode, hw]⟩

/-- Malformed: one resource, a missing availability, or an activity without modes. -/
example : ¬ WellFormed ((1, [[[1]]], [1]) : MultiModeRcpspFeasibilityInstance) ∧
    ¬ WellFormed ((2, [[[1, 0]]], [1]) : MultiModeRcpspFeasibilityInstance) ∧
    ¬ WellFormed ((2, [[]], [1, 1]) : MultiModeRcpspFeasibilityInstance) := by
  unfold WellFormed; decide

/-- A lone continuation bit is a truncated instance encoding. -/
example : multiModeRcpspFeasibilityDec [true] = false := by
  have h : bitDecode (α := MultiModeRcpspFeasibilityInstance) [true] = none := rfl
  simp [multiModeRcpspFeasibilityDec, h]

end MetaMathlibExt.Complexity.NPComplete.MultiModeRcpspFeasibility
