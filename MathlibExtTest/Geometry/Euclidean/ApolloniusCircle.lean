/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import MathlibExt.Geometry.Euclidean.ApolloniusCircle
import Mathlib.Tactic.NormNum

/-! Plain-import checks of the covering theorem for ratios above, below, and equal to one. -/

open EuclideanGeometry

/-- The ratio two puts the center beyond `3`, with diameter endpoints `2` and `6`. -/
example : {x : ℝ | dist x 0 = 2 * dist x 3} = Metric.sphere 4 2 ∧
    midpoint ℝ (2 : ℝ) 6 = 4 ∧ dist (2 : ℝ) 6 = 4 := by
  have h := circle_of_apollonius (V := ℝ) (k := 2) (by norm_num) (by norm_num)
    (a := 0) (b := 3) (by norm_num)
  dsimp only at h
  rcases h with ⟨hl, _, _, _, _, _, _, hm, hd, _, _⟩
  constructor
  · norm_num [AffineMap.lineMap_apply_ring, Real.dist_eq] at hl ⊢
    exact hl
  · constructor
    · norm_num [AffineMap.lineMap_apply_ring] at hm
      exact hm
    · norm_num [AffineMap.lineMap_apply_ring, Real.dist_eq] at hd ⊢

/-- With ratio one half the center is on the other side of `0`. -/
example : {x : ℝ | dist x 0 = (1 / 2 : ℝ) * dist x 3} = Metric.sphere (-1) 2 := by
  have h := circle_of_apollonius (V := ℝ) (k := 1 / 2) (by norm_num) (by norm_num)
    (a := 0) (b := 3) (by norm_num)
  dsimp only at h
  have hl := h.1
  norm_num [AffineMap.lineMap_apply_ring, Real.dist_eq] at hl ⊢
  exact hl

/-- At ratio one the covering theorem identifies the perpendicular bisector and hence its
midpoint belongs to the equidistant locus. -/
example : (1 : ℝ) ∈ {x : ℝ | dist x 0 = 1 * dist x 2} := by
  have h := circle_of_apollonius (V := ℝ) (k := 2) (by norm_num) (by norm_num)
    (a := 0) (b := 2) (by norm_num)
  dsimp only at h
  obtain ⟨_, _, _, _, _, _, _, _, _, hbis, _⟩ := h
  rw [hbis]
  change (1 : ℝ) ∈ AffineSubspace.perpBisector 0 2
  rw [AffineSubspace.mem_perpBisector_iff_dist_eq]
  norm_num [Real.dist_eq]
