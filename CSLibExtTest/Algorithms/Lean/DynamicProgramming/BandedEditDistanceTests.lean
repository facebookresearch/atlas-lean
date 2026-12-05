/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Algorithms.Lean.DynamicProgramming.BandedEditDistance
public meta import CSLibExt.Algorithms.Lean.DynamicProgramming.BandedEditDistance
import all CSLibExt.Algorithms.Lean.DynamicProgramming.EditDistance.Algorithm

/-!
# Banded edit distance tests

Kernel-checked values and costs on small lists, including bands too narrow for the distance,
lengths that differ by more than the band, and the band `d = 0`; one application of the theorem;
and an executable comparison with the full table on all binary lists of length at most four.
-/

public section

namespace CSLibExtTest.Algorithms.Lean.DynamicProgramming.BandedEditDistance

open Cslib.Algorithms.Lean

-- `kitten` and `sitting` are at distance `3`; seven rows of seven band positions.
example : (bandedEditDistance "kitten".toList "sitting".toList 3).ret = 3 ∧
    (bandedEditDistance "kitten".toList "sitting".toList 3).time = 49 := by decide

-- With band `2` the distance `3` is reported as `d + 1 = 3`, and with band `1` as `2`.
example : (bandedEditDistance "kitten".toList "sitting".toList 2).ret = 3 ∧
    (bandedEditDistance "kitten".toList "sitting".toList 2).time = 35 := by decide
example : (bandedEditDistance "kitten".toList "sitting".toList 1).ret = 2 ∧
    (bandedEditDistance "kitten".toList "sitting".toList 1).time = 21 := by decide

-- Lengths differing by more than the band: the end cell lies off the band.
example : (bandedEditDistance [1, 2, 3, 4] [1] 1).ret = 2 ∧
    (bandedEditDistance [1, 2, 3, 4] [1] 1).time = 15 := by decide

-- The band `0` is the diagonal.
example : (bandedEditDistance [1, 2] [1, 2] 0).ret = 0 ∧
    (bandedEditDistance [1, 2] [1, 2] 0).time = 3 := by decide
example : (bandedEditDistance [1, 2] [2, 1] 0).ret = 1 ∧
    (bandedEditDistance [1, 2] [2, 1] 0).time = 3 := by decide

-- Empty lists.
example : (bandedEditDistance ([] : List ℕ) [] 2).ret = 0 ∧
    (bandedEditDistance ([] : List ℕ) [] 2).time = 5 := by decide
example : (bandedEditDistance ([] : List ℕ) [1, 2, 3] 2).ret = 3 ∧
    (bandedEditDistance ([] : List ℕ) [1, 2, 3] 2).time = 5 := by decide
example : (bandedEditDistance [1, 2, 3] ([] : List ℕ) 4).ret = 3 ∧
    (bandedEditDistance [1, 2, 3] ([] : List ℕ) 4).time = 36 := by decide

-- With band `0`, the banded value is `0` exactly for equal lists.
example (s t : List ℕ) : (bandedEditDistance s t 0).ret = 0 ↔ s = t := by
  rw [bandedEditDistance_eq, ← editDistance_eq_zero_iff]
  simp only
  omega

-- All binary lists of length at most four.
def binaryLists : List (List Bool) :=
  (List.range 5).flatMap fun n => (List.range (2 ^ n)).map fun m =>
    (List.range n).map fun i => m.testBit i

#guard binaryLists.length = 31

#guard binaryLists.all fun s => binaryLists.all fun t => (List.range 5).all fun d =>
  (bandedEditDistance s t d).ret == min (editDistance s t).ret.distance (d + 1) &&
    (bandedEditDistance s t d).time == (s.length + 1) * (2 * d + 1)

end CSLibExtTest.Algorithms.Lean.DynamicProgramming.BandedEditDistance
