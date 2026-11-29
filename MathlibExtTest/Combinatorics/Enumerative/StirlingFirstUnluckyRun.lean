/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Combinatorics.Enumerative.StirlingFirstUnluckyRun

open MetaMathlibExt

-- In 223311 the theorem applies to cars 2 through 4 (zero-based indices 1 through 3).
private theorem intermediateSpots (i : Fin 6) (hi : 2 ≤ i.val + 1) (hix : i.val + 1 ≤ 4) :
    stirlingParkSpot (n := 3) ![2, 2, 3, 3, 1, 1] i = 2 + i.val :=
  stirlingParkSpot_before_second_lucky 3 _ (by unfold IsStirlingPermutation; decide)
    5 (by decide) (by decide) i hi hix

-- All three cars extend the block. Car 5, the second lucky car, parks to its left instead.
private theorem entireTrace : let w : Fin 6 → ℕ := ![2, 2, 3, 3, 1, 1]
    stirlingLuckySet (n := 3) w = {1, 5} ∧
      (fun i => stirlingParkSpot (n := 3) w i) = ![2, 3, 4, 5, 1, 6] := by decide

-- In 1122 there is no second lucky car, even though the first car is lucky.
private theorem noSecondLucky : ¬ ∃ x ∈ stirlingLuckySet (n := 2) ![1, 1, 2, 2],
    ((stirlingLuckySet (n := 2) ![1, 1, 2, 2]).filter (· < x)).card = 1 := by
  rw [stirlingLuckySet_small.1]
  rintro ⟨x, hx, h⟩
  obtain rfl := Finset.mem_singleton.mp hx
  revert h
  decide

-- In 1221, x = 2 satisfies the rank condition but the intermediate interval is empty.
private theorem emptyRun : let s := stirlingLuckySet (n := 2) ![1, 2, 2, 1]
    2 ∈ s ∧ (s.filter (· < 2)).card = 1 ∧
      ¬ ∃ i : Fin 4, 2 ≤ i.val + 1 ∧ i.val + 1 ≤ 2 - 1 := by decide

-- Knowing only that x is lucky is insufficient: car 4 in 133221 is third, not second.
private theorem wrongRank : let w : Fin 6 → ℕ := ![1, 3, 3, 2, 2, 1]
    IsStirlingPermutation 3 w ∧ stirlingLuckySet (n := 3) w = {1, 2, 4} ∧
      stirlingParkSpot (n := 3) w 1 ≠ w 0 + 1 := by
  dsimp only
  exact ⟨by unfold IsStirlingPermutation; decide, by decide, by decide⟩

-- Without the range hypothesis, 0 normalizes to spot 1 but does not count as lucky.
private theorem rawZero : let w : Fin 4 → ℕ := ![2, 0, 0, 4]
    stirlingLuckySet (n := 2) w = {1, 4} ∧ stirlingParkSpot (n := 2) w 1 ≠ w 0 + 1 := by decide

-- On a non-Stirling word a car can fall back to its already occupied preference.
private theorem exhaustedSuffix : let w : Fin 4 → ℕ := ![4, 4, 4, 4]
    ¬ IsStirlingPermutation 2 w ∧
      (fun i => stirlingParkSpot (n := 2) w i) = ![4, 4, 4, 4] := by
  dsimp only
  exact ⟨by unfold IsStirlingPermutation; decide, by decide⟩
