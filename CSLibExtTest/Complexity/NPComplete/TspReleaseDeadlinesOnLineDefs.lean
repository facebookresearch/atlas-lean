/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import CSLibExt.Complexity.NPComplete.TspReleaseDeadlinesOnLineDefs
import Mathlib.Tactic.IntervalCases

namespace MetaMathlibExt.Complexity.NPComplete.TspReleaseDeadlinesOnLine

open MetaMathlibExt.BitstringEncoding (bitDecode bitDecode_bitEncode bitEncode)

example (i : TspReleaseDeadlinesOnLineInstance) :
    tspReleaseDeadlinesOnLineDec (bitEncode i) = true ↔
      WellFormed i ∧ TspReleaseDeadlinesOnLineFeasible i := by
  simp [tspReleaseDeadlinesOnLineDec, bitDecode_bitEncode]

/-- Start at `0`; jobs at locations `1` and `3`, released at `0`, with deadlines `d₀` and `d₁`. -/
private abbrev two (d₀ d₁ : ℕ) : TspReleaseDeadlinesOnLineInstance := (0, [(1, 0, d₀), (3, 0, d₁)])

/-- Visit location `1` at time `1`, then location `3` at time `3`. -/
private theorem two_feasible : TspReleaseDeadlinesOnLineFeasible (two 5 5) :=
  ⟨[0, 1], by decide, fun a => [1, 3].getD a 0, by decide, by decide, by decide⟩

/-- With deadlines `1` and `2`, the job at `3` cannot be reached by time `2` in either order. -/
private theorem two_infeasible : ¬ TspReleaseDeadlinesOnLineFeasible (two 1 2) := by
  rintro ⟨order, hp, t, hwin, hhead, hzip⟩
  change order.Perm (List.range 2) at hp
  have hw0 := hwin 0 (by decide)
  have hw1 := hwin 1 (by decide)
  change 0 ≤ t 0 ∧ t 0 ≤ 1 at hw0
  change 0 ≤ t 1 ∧ t 1 ≤ 2 at hw1
  have hlen : order.length = 2 := by simpa using hp.length_eq
  rcases order with _ | ⟨a, _ | ⟨b, _ | ⟨c, l⟩⟩⟩ <;> simp at hlen
  have ha : a < 2 := by simpa using hp.mem_iff.mp (by simp : a ∈ [a, b])
  have hb : b < 2 := by simpa using hp.mem_iff.mp (by simp : b ∈ [a, b])
  have hab : a ≠ b := by simpa using hp.nodup_iff.mpr List.nodup_range
  have hz := hzip (a, b) (by simp)
  have hh := hhead a (by simp)
  interval_cases a <;> interval_cases b
  · exact hab rfl
  · change t 0 + 2 ≤ t 1 at hz
    change 1 ≤ t 0 at hh
    omega
  · change 3 ≤ t 1 at hh
    omega
  · exact hab rfl

/-- The decision problem accepts the encoding of `two 5 5`. -/
example : tspReleaseDeadlinesOnLineDec (bitEncode (two 5 5)) = true := by
  have hw : WellFormed (two 5 5) := by unfold WellFormed; decide
  simp [tspReleaseDeadlinesOnLineDec, bitDecode_bitEncode, hw, two_feasible]

/-- It rejects the encoding of the well-formed instance `two 1 2`. -/
example : WellFormed (two 1 2) ∧ tspReleaseDeadlinesOnLineDec (bitEncode (two 1 2)) = false := by
  refine ⟨by unfold WellFormed; decide, ?_⟩
  simp [tspReleaseDeadlinesOnLineDec, bitDecode_bitEncode, two_infeasible]

/-- Waiting is allowed: the job at `1` released at `5` is served at time `5`, after arriving at
time `1`. -/
example : TspReleaseDeadlinesOnLineFeasible (0, [(1, 5, 6)]) :=
  ⟨[0], by decide, fun _ => 5, by decide, by decide, by decide⟩

/-- Travel takes the distance in either direction: from `5`, location `2` is `3` units away, so
deadline `2` is missed. -/
example : ¬ TspReleaseDeadlinesOnLineFeasible (5, [(2, 0, 2)]) := by
  rintro ⟨order, hp, t, hwin, hhead, -⟩
  change order.Perm (List.range 1) at hp
  have hw := hwin 0 (by decide)
  change 0 ≤ t 0 ∧ t 0 ≤ 2 at hw
  have hord : order = [0] := by simpa using hp
  subst hord
  have hh := hhead 0 (by simp)
  change 3 ≤ t 0 at hh
  omega

/-- Malformed: no jobs. The empty order is vacuously feasible, so `WellFormed` is what rejects
the instance. -/
example : TspReleaseDeadlinesOnLineFeasible (0, []) ∧
    ¬ WellFormed ((0, []) : TspReleaseDeadlinesOnLineInstance) ∧
    tspReleaseDeadlinesOnLineDec (bitEncode ((0, []) : TspReleaseDeadlinesOnLineInstance)) =
      false := by
  have hw : ¬ WellFormed ((0, []) : TspReleaseDeadlinesOnLineInstance) := by
    unfold WellFormed; decide
  refine ⟨⟨[], by decide, fun _ => 0, by decide, by decide, by decide⟩, hw, ?_⟩
  simp [tspReleaseDeadlinesOnLineDec, bitDecode_bitEncode, hw]

/-- A lone continuation bit is a truncated instance encoding. -/
example : tspReleaseDeadlinesOnLineDec [true] = false := by
  have h : bitDecode (α := TspReleaseDeadlinesOnLineInstance) [true] = none := rfl
  simp [tspReleaseDeadlinesOnLineDec, h]

end MetaMathlibExt.Complexity.NPComplete.TspReleaseDeadlinesOnLine
