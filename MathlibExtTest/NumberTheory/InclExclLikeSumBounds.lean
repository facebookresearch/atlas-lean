/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.NumberTheory.InclExclLikeSumBounds
import Mathlib.Tactic.NormNum

namespace MetaMathlibExt.inclExclLikeSum_bounds_summary

-- At the minimum dimension, the two tie conventions realize opposite endpoints.
example :
    inclExclLikeSum round (fun _ : Fin 2 => (1 / 2 : ℝ)) = 1 ∧
      inclExclLikeSum (fun y : ℝ => ⌈y - 1 / 2⌉) (fun _ : Fin 2 => (1 / 2 : ℝ)) = -1 := by
  have h := (inclExclLikeSum_bounds_summary (n := 2) (by decide)).2.1
  norm_num at h
  exact ⟨h.2.2.2, h.2.1⟩

-- At three quarters the largest subset in dimension two has displacement exactly one half.
example : inclExclLikeSum Int.ceil (fun _ : Fin 2 => (3 / 4 : ℝ)) = 0 ∧
    inclExclLikeSum (fun y : ℝ => ⌈y - 1 / 2⌉) (fun _ : Fin 2 => (3 / 4 : ℝ)) = 1 := by
  have h := (inclExclLikeSum_bounds_summary (n := 2) (by decide)).2.2.2
  norm_num at h
  omega

-- The lower perturbation in odd dimension attains the strict upper bound for floor.
example : inclExclLikeSum Int.floor (fun _ : Fin 3 => (7 / 18 : ℝ)) = 1 ∧
    inclExclLikeSum round (fun _ : Fin 3 => (7 / 18 : ℝ)) = -2 := by
  have h := (inclExclLikeSum_bounds_summary (n := 3) (by decide)).2.2.1
  norm_num at h
  omega

-- At the minimum dimension, the ceiling sum lies between zero and one for every tuple.
example (x : Fin 2 → ℝ) :
    0 ≤ inclExclLikeSum Int.ceil x ∧ inclExclLikeSum Int.ceil x ≤ 1 := by
  simpa using (inclExclLikeSum_ceil_extrema (n := 2) (by decide)).1 x

-- The two constant tuples attain the lower and upper endpoints in dimension three.
example : inclExclLikeSum Int.ceil (fun _ : Fin 3 => (11 / 18 : ℝ)) = -1 ∧
    inclExclLikeSum Int.ceil (fun _ : Fin 3 => (1 / 2 : ℝ)) = 2 := by
  have h := (inclExclLikeSum_ceil_extrema (n := 3) (by decide)).2
  norm_num at h
  exact h

-- The two diagonal witnesses in dimension two have sums 0 + 0 - 1 and 1 + 1 - 1.
example : inclExclLikeSum round ![(1 / 4 : ℝ), 1 / 4] = -1 ∧
    inclExclLikeSum round ![(1 / 2 : ℝ), 1 / 2] = 1 := by
  have hquarter : round (1 / 4 : ℝ) = 0 := by norm_num [round_eq_iff]
  have hhalf : round (1 / 2 : ℝ) = 1 := by norm_num [round_eq_iff]
  constructor
  · rw [inclExclLikeSum_two, hquarter, show (1 / 4 : ℝ) + 1 / 4 = 1 / 2 by norm_num, hhalf]
    norm_num
  · rw [inclExclLikeSum_two, hhalf, show (1 / 2 : ℝ) + 1 / 2 = 1 by norm_num]
    norm_num

-- An off-diagonal tuple has rounded terms 0, 1 and 1 and lies inside the bounds.
example : inclExclLikeSum round ![(1 / 4 : ℝ), 1 / 2] = 0 := by
  have hquarter : round (1 / 4 : ℝ) = 0 := by norm_num [round_eq_iff]
  have hhalf : round (1 / 2 : ℝ) = 1 := by norm_num [round_eq_iff]
  have hthreeQuarter : round ((1 / 4 : ℝ) + 1 / 2) = 1 := by norm_num [round_eq_iff]
  rw [inclExclLikeSum_two, hquarter, hhalf, hthreeQuarter]
  norm_num

-- Use both the pointwise and the attainment clauses of the public theorem at n = 2.
example (x : Fin 2 → ℝ) :
    (-1 ≤ inclExclLikeSum round x ∧ inclExclLikeSum round x ≤ 1) ∧
      inclExclLikeSum round (fun _ : Fin 2 => (1 / 4 : ℝ)) = -1 ∧
      inclExclLikeSum round (fun _ : Fin 2 => (1 / 2 : ℝ)) = 1 := by
  obtain ⟨hbounds, hmin, hmax⟩ := inclExclLikeSum_round_extrema (n := 2) (by decide)
  exact ⟨by simpa using hbounds x, by convert hmin using 2 <;> norm_num,
    by simpa using hmax⟩

-- In dimension two, the three ceiling intervals imply the pointwise bounds directly.
example (a b : ℝ) :
    -1 ≤ inclExclLikeSum (fun y : ℝ => ⌈y - 1 / 2⌉) ![a, b] ∧
      inclExclLikeSum (fun y : ℝ => ⌈y - 1 / 2⌉) ![a, b] ≤ 1 := by
  rw [inclExclLikeSum_two]
  have ha := Int.ceil_eq_iff.mp (rfl : ⌈a - 1 / 2⌉ = _)
  have hb := Int.ceil_eq_iff.mp (rfl : ⌈b - 1 / 2⌉ = _)
  have hab := Int.ceil_eq_iff.mp (rfl : ⌈a + b - 1 / 2⌉ = _)
  have hlo : -2 < ⌈a - 1 / 2⌉ + ⌈b - 1 / 2⌉ - ⌈a + b - 1 / 2⌉ := by
    exact_mod_cast (show (-2 : ℝ) < (⌈a - 1 / 2⌉ : ℝ) + ⌈b - 1 / 2⌉ - ⌈a + b - 1 / 2⌉ by
      linarith [ha.2, hb.2, hab.1])
  have hhi : ⌈a - 1 / 2⌉ + ⌈b - 1 / 2⌉ - ⌈a + b - 1 / 2⌉ < 2 := by
    exact_mod_cast (show (⌈a - 1 / 2⌉ : ℝ) + ⌈b - 1 / 2⌉ - ⌈a + b - 1 / 2⌉ < 2 by
      linarith [ha.1, hb.1, hab.2])
  omega

-- The two constant witnesses give 0 + 0 - 1 and 1 + 1 - 1.
example : inclExclLikeSum (fun y : ℝ => ⌈y - 1 / 2⌉) ![(1 / 2 : ℝ), 1 / 2] = -1 ∧
    inclExclLikeSum (fun y : ℝ => ⌈y - 1 / 2⌉) ![(3 / 4 : ℝ), 3 / 4] = 1 := by
  have hhalf : ⌈(1 / 2 : ℝ) - 1 / 2⌉ = 0 := by norm_num
  have hquarter : ⌈(3 / 4 : ℝ) - 1 / 2⌉ = 1 := by norm_num [Int.ceil_eq_iff]
  have hhalfSum : ⌈(1 / 2 : ℝ) + 1 / 2 - 1 / 2⌉ = 1 := by norm_num [Int.ceil_eq_iff]
  have hquarterSum : ⌈(3 / 4 : ℝ) + 3 / 4 - 1 / 2⌉ = 1 := by norm_num
  simp only [inclExclLikeSum_two, hhalf, hquarter, hhalfSum, hquarterSum]
  decide

example (x : Fin 2 → ℝ) :
    (-1 ≤ inclExclLikeSum (fun y : ℝ => ⌈y - 1 / 2⌉) x ∧
      inclExclLikeSum (fun y : ℝ => ⌈y - 1 / 2⌉) x ≤ 1) ∧
      inclExclLikeSum (fun y : ℝ => ⌈y - 1 / 2⌉) (fun _ : Fin 2 => (1 / 2 : ℝ)) = -1 ∧
      inclExclLikeSum (fun y : ℝ => ⌈y - 1 / 2⌉) (fun _ : Fin 2 => (3 / 4 : ℝ)) = 1 := by
  obtain ⟨hbounds, hmin, hmax⟩ := inclExclLikeSum_roundDown_extrema (n := 2) (by decide)
  exact ⟨by simpa using hbounds x, by simpa using hmin, by convert hmax using 2 <;> norm_num⟩

end MetaMathlibExt.inclExclLikeSum_bounds_summary
