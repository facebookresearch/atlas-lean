/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import CSLibExt.Complexity.NPComplete.ConsistencyOfDatabaseFrequencyTablesDefs

namespace MetaMathlibExt.Complexity.NPComplete.ConsistencyOfDatabaseFrequencyTables

open MetaMathlibExt.BitstringEncoding (bitDecode bitDecode_bitEncode bitEncode)

/-- The decision problem accepts an encoded instance exactly when it is well formed and feasible. -/
private theorem dec_bitEncode (i : FrequencyTablesInstance) :
    frequencyTablesDec (bitEncode i) = true ↔ WellFormed i ∧ FrequencyTablesFeasible i := by
  simp [frequencyTablesDec, bitDecode_bitEncode]

/-- Two objects; attribute `0` with two values and attribute `1` with one; a table saying one
object has each value of attribute `0`; and the given known values. -/
private abbrev split (K : List (ℕ × ℕ × ℕ)) : FrequencyTablesInstance :=
  ([true, true], [2, 1], [((0, 1), [[1], [1]])], K)

/-- `domSize` and `entry` read missing entries as `0`. -/
example : domSize (split []) 0 = 2 ∧ domSize (split []) 5 = 0 ∧ entry [[1], [1]] 1 0 = 1 ∧
    entry [[1], [1]] 2 0 = 0 := by
  decide

/-- Giving object `v` the value `v` of attribute `0` matches the table and the known value
of object `0`. -/
example : frequencyTablesDec (bitEncode (split [(0, 0, 0)])) = true :=
  (dec_bitEncode _).2 ⟨by unfold WellFormed domSize; decide,
    fun a v => if a = 0 then v else 0, by decide, by decide, by decide⟩

/-- If both objects are known to have value `1`, no object has value `0`, against the table. -/
private theorem both_one_infeasible : ¬ FrequencyTablesFeasible (split [(0, 0, 1), (1, 0, 1)]) := by
  rintro ⟨g, -, hk, ht⟩
  have g0 : g 0 0 = 1 := hk (0, 0, 1) (by simp)
  have g1 : g 0 1 = 1 := hk (1, 0, 1) (by simp)
  have h := ht _ (List.mem_singleton_self _) 0 (by decide) 0 (by decide)
  have he : ((Finset.range 2).filter fun v => g 0 v = 0 ∧ g 1 v = 0) = ∅ := by
    refine Finset.filter_eq_empty_iff.mpr fun v hv => ?_
    obtain rfl | rfl : v = 0 ∨ v = 1 := by simp at hv; omega
    · simp [g0]
    · simp [g1]
  change ((Finset.range 2).filter fun v => g 0 v = 0 ∧ g 1 v = 0).card = 1 at h
  rw [he] at h
  exact absurd h (by decide)

/-- The decision problem rejects the well-formed tables with the conflicting known values. -/
example : WellFormed (split [(0, 0, 1), (1, 0, 1)]) ∧
    frequencyTablesDec (bitEncode (split [(0, 0, 1), (1, 0, 1)])) = false :=
  ⟨by unfold WellFormed domSize; decide,
    by simp [frequencyTablesDec, bitDecode_bitEncode, both_one_infeasible]⟩

/-- Objects are listed as `true` entries; a `false` entry is malformed, though without tables
the instance is trivially consistent. -/
example : FrequencyTablesFeasible (([false], [1], [], []) : FrequencyTablesInstance) ∧
    ¬ WellFormed (([false], [1], [], []) : FrequencyTablesInstance) :=
  ⟨⟨fun _ _ => 0, by decide, by decide, by decide⟩, by unfold WellFormed domSize; decide⟩

/-- Malformed: a table entry `0`, a table whose counts do not add up to the number of objects,
and a known value outside the domain. -/
example : ¬ WellFormed (([true], [2, 1], [((0, 1), [[1], [0]])], []) : FrequencyTablesInstance) ∧
    ¬ WellFormed (([true], [2, 1], [((0, 1), [[1], [1]])], []) : FrequencyTablesInstance) ∧
    ¬ WellFormed (split [(0, 0, 2)]) := by
  refine ⟨?_, ?_, ?_⟩ <;> (unfold WellFormed domSize; decide)

/-- A lone continuation bit is a truncated instance encoding. -/
example : frequencyTablesDec [true] = false := by
  have h : bitDecode (α := FrequencyTablesInstance) [true] = none := rfl
  simp [frequencyTablesDec, h]

end MetaMathlibExt.Complexity.NPComplete.ConsistencyOfDatabaseFrequencyTables
