/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Geometry.Euclidean.IncircleTangentLengths
import Mathlib.Tactic.NormNum

open scoped BigOperators

namespace MathlibExtTest.IncircleTangentLengths

variable {V P : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [MetricSpace P]
  [NormedAddTorsor V P]

/-- If the opposite side lengths at the three vertices are `5`, `4`, and `3`, the tangent
lengths are `1`, `2`, and `3`. At vertex zero both distinct touchpoints are tested. -/
example (t : Affine.Triangle ℝ P) (ha : dist (t.points 1) (t.points 2) = 5)
    (hb : dist (t.points 2) (t.points 0) = 4) (hc : dist (t.points 0) (t.points 1) = 3) :
    dist (t.points 0) (t.touchpoint ∅ 1) = 1 ∧
    dist (t.points 0) (t.touchpoint ∅ 2) = 1 ∧
    dist (t.points 1) (t.touchpoint ∅ 2) = 2 ∧
    dist (t.points 2) (t.touchpoint ∅ 0) = 3 := by
  have hs : (∑ k : Fin 3, dist (t.points (k + 1)) (t.points (k + 2))) = 12 := by
    rw [Fin.sum_univ_three]
    change dist (t.points 1) (t.points 2) + dist (t.points 2) (t.points 0) +
      dist (t.points 0) (t.points 1) = _
    norm_num [ha, hb, hc]
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [t.dist_touchpoint_eq_semiperimeter_sub 0 1 (by decide), hs]
    change (12 : ℝ) / 2 - dist (t.points 1) (t.points 2) = 1
    norm_num [ha]
  · rw [t.dist_touchpoint_eq_semiperimeter_sub 0 2 (by decide), hs]
    change (12 : ℝ) / 2 - dist (t.points 1) (t.points 2) = 1
    norm_num [ha]
  · rw [t.dist_touchpoint_eq_semiperimeter_sub 1 2 (by decide), hs]
    change (12 : ℝ) / 2 - dist (t.points 2) (t.points 0) = 2
    norm_num [hb]
  · rw [t.dist_touchpoint_eq_semiperimeter_sub 2 0 (by decide), hs]
    change (12 : ℝ) / 2 - dist (t.points 0) (t.points 1) = 3
    norm_num [hc]

/-- The side opposite vertex one is strictly shorter than the semiperimeter. -/
example (t : Affine.Triangle ℝ P) :
    0 < (∑ k : Fin 3, dist (t.points (k + 1)) (t.points (k + 2))) / 2 -
      dist (t.points 2) (t.points 0) :=
  t.semiperimeter_sub_opposite_pos 1

end MathlibExtTest.IncircleTangentLengths
