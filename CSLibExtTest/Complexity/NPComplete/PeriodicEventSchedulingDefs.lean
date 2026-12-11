/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import CSLibExt.Complexity.NPComplete.PeriodicEventSchedulingDefs
import Mathlib.Tactic.NormNum

namespace MetaMathlibExt.Complexity.NPComplete.PeriodicEventScheduling

open MetaMathlibExt.BitstringEncoding (bitDecode bitDecode_bitEncode bitEncode)

/-- The decision problem accepts exactly the encodings of well-formed feasible instances. -/
example (i : PeriodicEventSchedulingInstance) :
    periodicEventSchedulingDec (bitEncode i) = true ↔
      WellFormed i ∧ PeriodicEventSchedulingFeasible i := by
  simp [periodicEventSchedulingDec, bitDecode_bitEncode]

/-- Two events, period `3`, and one activity from event `0` to event `1` with tension exactly
`1`. -/
private abbrev one : PeriodicEventSchedulingInstance := (2, 3, [(0, 1, (1, 0), (1, 0))])

/-- The activity of `one` and the same activity backwards, both with tension exactly `1`. -/
private abbrev both : PeriodicEventSchedulingInstance :=
  (2, 3, [(0, 1, (1, 0), (1, 0)), (1, 0, (1, 0), (1, 0))])

/-- Event `0` at time `0` and event `1` at time `1` give the activity tension `1`. -/
private theorem one_feasible : PeriodicEventSchedulingFeasible one := by
  refine ⟨fun v => if v = 0 then 0 else 1, by decide, fun a ha => ?_⟩
  simp only [List.mem_singleton] at ha
  subst ha
  exact ⟨1, by norm_num, by norm_num, by unfold Int.ModEq; decide⟩

/-- A bound below `0`: tension `-1` is `2` modulo the period `3`. -/
example : PeriodicEventSchedulingFeasible (2, 3, [(0, 1, (0, 1), (0, 1))]) := by
  refine ⟨fun v => if v = 0 then 0 else 2, by decide, fun a ha => ?_⟩
  simp only [List.mem_singleton] at ha
  subst ha
  exact ⟨-1, by norm_num, by norm_num, by unfold Int.ModEq; decide⟩

/-- The two tensions `π 1 - π 0` and `π 0 - π 1` add up to `0`, never to `1 + 1 = 2`, modulo
`3`. -/
private theorem both_infeasible : ¬ PeriodicEventSchedulingFeasible both := by
  rintro ⟨π, -, h⟩
  obtain ⟨x, hx1, hx2, hx⟩ := h (0, 1, (1, 0), (1, 0)) (by simp)
  obtain ⟨y, hy1, hy2, hy⟩ := h (1, 0, (1, 0), (1, 0)) (by simp)
  unfold Int.ModEq at hx hy
  push_cast at hx1 hx2 hy1 hy2 hx hy
  omega

/-- The decision problem accepts the encoding of `one`. -/
example : periodicEventSchedulingDec (bitEncode one) = true := by
  have hw : WellFormed one := by unfold WellFormed; decide
  simp [periodicEventSchedulingDec, bitDecode_bitEncode, hw, one_feasible]

/-- It rejects the encoding of the well-formed instance `both`. -/
example : WellFormed both ∧ periodicEventSchedulingDec (bitEncode both) = false := by
  refine ⟨by unfold WellFormed; decide, ?_⟩
  simp [periodicEventSchedulingDec, bitDecode_bitEncode, both_infeasible]

/-- Malformed: an activity from event `0` to itself, with tension `0`, which is feasible. -/
example : PeriodicEventSchedulingFeasible (1, 3, [(0, 0, (0, 0), (0, 0))]) ∧
    ¬ WellFormed ((1, 3, [(0, 0, (0, 0), (0, 0))]) : PeriodicEventSchedulingInstance) := by
  refine ⟨⟨fun _ => 0, by decide, fun a ha => ?_⟩, by unfold WellFormed; decide⟩
  simp only [List.mem_singleton] at ha
  subst ha
  exact ⟨0, le_rfl, le_rfl, rfl⟩

/-- Malformed: the period `0`, or an activity naming the missing event `2`. -/
example : ¬ WellFormed ((0, 0, []) : PeriodicEventSchedulingInstance) ∧
    ¬ WellFormed ((2, 3, [(0, 2, (0, 0), (0, 0))]) : PeriodicEventSchedulingInstance) := by
  unfold WellFormed; decide

/-- A lone continuation bit is a truncated instance encoding. -/
example : periodicEventSchedulingDec [true] = false := by
  have h : bitDecode (α := PeriodicEventSchedulingInstance) [true] = none := rfl
  simp [periodicEventSchedulingDec, h]

end MetaMathlibExt.Complexity.NPComplete.PeriodicEventScheduling
