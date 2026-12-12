/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import CSLibExt.Complexity.NPComplete.KemenyScoreDefs
import Mathlib.Tactic.IntervalCases

namespace MetaMathlibExt.Complexity.NPComplete.KemenyScore

open MetaMathlibExt.BitstringEncoding (bitDecode bitDecode_bitEncode bitEncode)

/-- The decision problem accepts an encoded instance exactly when it is well formed and feasible. -/
private theorem dec_bitEncode (i : KemenyScoreInstance) :
    kemenyScoreDec (bitEncode i) = true ↔ WellFormed i ∧ KemenyScoreFeasible i := by
  simp [kemenyScoreDec, bitDecode_bitEncode]

/-- Two candidates and two voters who agree. -/
private abbrev agree : KemenyScoreInstance := (2, [[0, 1], [0, 1]], 0)

/-- Two candidates and two voters who disagree. -/
private abbrev disagree : KemenyScoreInstance := (2, [[0, 1], [1, 0]], 0)

/-- The shared ranking of two agreeing voters has no inversion against either ballot. -/
private theorem agree_feasible : KemenyScoreFeasible agree := ⟨[0, 1], by decide, by decide⟩

/-- Each of the two rankings of two candidates disagrees with one of two opposite ballots. -/
private theorem disagree_not_feasible : ¬ KemenyScoreFeasible disagree := by
  rintro ⟨π, hπ, hle⟩
  obtain ⟨a, b, rfl⟩ : ∃ a b, π = [a, b] := by
    match π, hπ.length_eq with
    | [a, b], _ => exact ⟨a, b, rfl⟩
  have ha : a < 2 := by simpa using hπ.subset (List.mem_cons_self ..)
  have hb : b < 2 := by simpa using hπ.subset (List.mem_cons_of_mem _ (List.mem_singleton_self _))
  interval_cases a <;> interval_cases b <;>
    first
    | exact absurd hπ (by decide)
    | exact absurd hle (by decide)

/-- The decision problem accepts two agreeing voters with bound `0`. -/
example : kemenyScoreDec (bitEncode agree) = true :=
  (dec_bitEncode _).2 ⟨by unfold WellFormed; decide, agree_feasible⟩

/-- It rejects two opposite voters with bound `0`, a well-formed instance of Kemeny score `1`. -/
example : WellFormed disagree ∧ kemenyScoreDec (bitEncode disagree) = false :=
  ⟨by unfold WellFormed; decide, by
    simp [kemenyScoreDec, bitDecode_bitEncode, disagree_not_feasible]⟩

/-- It rejects a malformed feasible instance: the ballot `[0]` misses a candidate and counts no
inversion, and only the requirement that ballots be rankings rejects it. -/
example : KemenyScoreFeasible ((2, [[0]], 0) : KemenyScoreInstance) ∧
    kemenyScoreDec (bitEncode ((2, [[0]], 0) : KemenyScoreInstance)) = false := by
  have hw : ¬ WellFormed ((2, [[0]], 0) : KemenyScoreInstance) := by unfold WellFormed; decide
  exact ⟨⟨[0, 1], by decide, by decide⟩, by simp [kemenyScoreDec, bitDecode_bitEncode, hw]⟩

/-- Malformed: a ballot repeats a candidate. -/
example : ¬ WellFormed ((2, [[0, 0]], 1) : KemenyScoreInstance) := by unfold WellFormed; decide

/-- A lone continuation bit is a truncated instance encoding. -/
example : kemenyScoreDec [true] = false := by
  have h : bitDecode (α := KemenyScoreInstance) [true] = none := rfl
  simp [kemenyScoreDec, h]

end MetaMathlibExt.Complexity.NPComplete.KemenyScore
