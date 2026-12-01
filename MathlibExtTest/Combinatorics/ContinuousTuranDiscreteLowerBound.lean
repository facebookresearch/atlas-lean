/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Combinatorics.ContinuousTuranDiscreteLowerBound

open MetaMathlibExt

-- There are no avoiding competitors for the empty pattern, even on a nonempty grid.
example : patternEx 2 ∅ = 0 ∧ opx 2 ∅ = 0 :=
  ⟨patternEx_empty 2, opx_empty 2⟩

-- A singleton is contained in any nonempty competitor, leaving only the empty one.
example : patternEx 2 {(3, -1)} = 0 ∧ opx 2 {(3, -1)} = 0 :=
  ⟨patternEx_singleton 2 (3, -1), (osat_singleton_and_opx_singleton 2 (3, -1)).2⟩

-- An exact step of half a unit raises the grid index from zero to one.
example : ⌊(1 / 4 : ℝ) / (1 / 2)⌋₊ = 0 ∧ ⌊(3 / 4 : ℝ) / (1 / 2)⌋₊ = 1 := by
  constructor
  · apply (Nat.floor_eq_iff (by norm_num)).mpr
    norm_num
  · apply (Nat.floor_eq_iff (by norm_num)).mpr
    norm_num

example : ⌊(1 / 4 : ℝ) / (1 / 2)⌋₊ < ⌊(3 / 4 : ℝ) / (1 / 2)⌋₊ :=
  floor_lt_floor_of_add_le (by norm_num) (by norm_num) (by norm_num)

-- A nondegenerate client with two points in one row and a fractional column gap.
example :
    (fun n : ℕ => (patternEx n {(0, 0), (1 / 2, 0)} : ℝ)) =O[Filter.atTop]
      (fun n : ℕ => opx n {(0, 0), (1 / 2, 0)}) :=
  patternEx_isBigO_opx ((Set.finite_singleton _).insert _)
