/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import CSLibExt.Complexity.NPComplete.MedianStringEditDistanceDefs

namespace MetaMathlibExt.Complexity.NPComplete.MedianStringEditDistance

open MetaMathlibExt.BitstringEncoding (bitDecode bitDecode_bitEncode bitEncode)

/-- The decision problem accepts an encoded instance exactly when it is well formed and feasible. -/
private theorem dec_bitEncode (i : MedianStringEditDistanceInstance) :
    medianStringEditDistanceDec (bitEncode i) = true ↔
      WellFormed i ∧ MedianStringEditDistanceFeasible i := by
  simp [medianStringEditDistanceDec, bitDecode_bitEncode]

/-- Short name for the instance type. -/
private abbrev Inst : Type := MedianStringEditDistanceInstance

open Cslib.Algorithms.Lean (editDistance editDistance_self editDistance_eq_zero_iff
  editDistance_nil_left)

/-- Alphabet `{0, 1}`, two copies of `0`, bound `0`. -/
private abbrev yes : MedianStringEditDistanceInstance := (2, [[0], [0]], 0)

/-- Alphabet `{0, 1}`, the strings `0` and `1`, bound `0`. -/
private abbrev no : MedianStringEditDistanceInstance := (2, [[0], [1]], 0)

/-- The median `0` is at distance `0` from both strings. -/
private theorem yes_feasible : MedianStringEditDistanceFeasible yes :=
  ⟨[0], by decide, by simp [editDistance_self]⟩

/-- The decision problem accepts `yes`. -/
example : medianStringEditDistanceDec (bitEncode yes) = true :=
  (dec_bitEncode _).2 ⟨by unfold WellFormed; decide, yes_feasible⟩

/-- Total distance `0` forces the median to equal both `0` and `1`. -/
private theorem no_infeasible : ¬ MedianStringEditDistanceFeasible no := by
  rintro ⟨t, -, hsum⟩
  simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero,
    Nat.le_zero, Nat.add_eq_zero_iff] at hsum
  have h0 := (editDistance_eq_zero_iff t [0]).1 hsum.1
  have h1 := (editDistance_eq_zero_iff t [1]).1 hsum.2
  exact absurd (h0.symm.trans h1) (by decide)

/-- It rejects the well-formed instance `no`. -/
example : WellFormed no ∧ medianStringEditDistanceDec (bitEncode no) = false :=
  ⟨by unfold WellFormed; decide,
    by simp [medianStringEditDistanceDec, bitDecode_bitEncode, no_infeasible]⟩

/-- The edit distance from the empty word is the length of the other word. -/
example : (editDistance [] [0, 1, 1]).ret.distance = 3 := editDistance_nil_left _

/-- A letter outside the alphabet is malformed; the empty median is at distance `1`, within the
bound, so the instance is feasible. -/
example : MedianStringEditDistanceFeasible ((1, [[1]], 1) : Inst) ∧
    medianStringEditDistanceDec (bitEncode ((1, [[1]], 1) : Inst)) = false := by
  have hw : ¬ WellFormed ((1, [[1]], 1) : Inst) := by unfold WellFormed; decide
  exact ⟨⟨[], by simp, by simp [editDistance_nil_left]⟩,
    by simp [medianStringEditDistanceDec, bitDecode_bitEncode, hw]⟩

/-- An empty list of strings is malformed, although every median then has total distance `0`. -/
example : MedianStringEditDistanceFeasible ((2, [], 0) : Inst) ∧
    ¬ WellFormed ((2, [], 0) : Inst) :=
  ⟨⟨[], by simp, by simp⟩, by unfold WellFormed; decide⟩

/-- An empty alphabet is malformed. -/
example : ¬ WellFormed ((0, [[]], 0) : Inst) := by unfold WellFormed; decide

/-- A lone continuation bit is a truncated instance encoding. -/
example : medianStringEditDistanceDec [true] = false := by
  have h : bitDecode (α := MedianStringEditDistanceInstance) [true] = none := rfl
  simp [medianStringEditDistanceDec, h]

end MetaMathlibExt.Complexity.NPComplete.MedianStringEditDistance
