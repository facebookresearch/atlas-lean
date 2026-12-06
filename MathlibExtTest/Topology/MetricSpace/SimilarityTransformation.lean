/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Topology.MetricSpace.SimilarityTransformation
public import Mathlib.Tactic.NormNum

/-!
# Tests for similarity transformations of point families

On the real line, `x ↦ -2 x + 5` multiplies distances by `2`, the reflection `x ↦ -x + 2` maps
`(0, 1, 3)` to the congruent family `(2, 1, -1)`, a scale `2` never gives a congruent family of
two distinct points, a scale `-1` does, and a constant family is congruent to all its rescalings,
so the two distinct points of `congruent_smul_linearIsometry_add_iff` are needed.
-/

@[expose] public section

namespace MathlibExtTest.Topology.MetricSpace.SimilarityTransformation

/-- The identity isometry of the real line. -/
noncomputable abbrev idℝ : ℝ →ₗᵢ[ℝ] ℝ := LinearIsometry.id

/-- The reflection `x ↦ -x` of the real line. -/
noncomputable abbrev reflectℝ : ℝ →ₗᵢ[ℝ] ℝ := (LinearIsometryEquiv.neg ℝ).toLinearIsometry

/-- The points `0`, `1`, `3` of the real line. -/
abbrev v₃ : Fin 3 → ℝ := ![0, 1, 3]

/-- `x ↦ -2 x + 5` sends `1` and `4` to `3` and `-3`, at distance `6 = |-2| * 3`. -/
example : dist ((-2 : ℝ) • idℝ 1 + 5) ((-2 : ℝ) • idℝ 4 + 5) = 6 := by
  rw [dist_smul_linearIsometry_add, Real.dist_eq]
  norm_num

/-- The same distance computed from the points `3` and `-3` themselves. -/
example : dist ((-2 : ℝ) • idℝ 1 + 5) ((-2 : ℝ) • idℝ 4 + 5) = dist (3 : ℝ) (-3) := by
  norm_num

/-- The reflection `x ↦ -x + 2` sends `(0, 1, 3)` to `(2, 1, -1)`. -/
example : (fun i => reflectℝ (v₃ i) + 2) = ![2, 1, -1] := by
  funext i
  fin_cases i <;> norm_num

/-- The reflected family `(2, 1, -1)` is congruent to `(0, 1, 3)`. -/
example : Congruent (fun i => reflectℝ (v₃ i) + 2) v₃ :=
  congruent_linearIsometry_add reflectℝ 2 v₃

/-- `x ↦ -2 x + 5` sends `(0, 1, 3)` to a similar family. -/
example : Similar (fun i => (-2 : ℝ) • idℝ (v₃ i) + 5) v₃ :=
  similar_smul_linearIsometry_add (by norm_num) idℝ 5 v₃

/-- At scale `2` the image of the two distinct points `0`, `1` is not congruent to them. -/
example : ¬ Congruent (fun i => (2 : ℝ) • idℝ (v₃ i) + 5) v₃ := by
  rw [congruent_smul_linearIsometry_add_iff (i := 0) (j := 1) 2 idℝ 5 (by simp)]
  norm_num

/-- At scale `-1` the image of `(0, 1, 3)` is congruent to it. -/
example : Congruent (fun i => (-1 : ℝ) • reflectℝ (v₃ i) + 7) v₃ := by
  rw [congruent_smul_linearIsometry_add_iff (i := 0) (j := 1) (-1) reflectℝ 7 (by simp)]
  norm_num

/-- A constant family is congruent to its image at scale `2`, so the hypothesis of two distinct
points cannot be dropped from `congruent_smul_linearIsometry_add_iff`. -/
example : Congruent (fun i => (2 : ℝ) • idℝ ((fun _ : Fin 2 => (3 : ℝ)) i) + 0)
    (fun _ : Fin 2 => (3 : ℝ)) :=
  Congruent.of_dist_eq fun _ _ => by simp

end MathlibExtTest.Topology.MetricSpace.SimilarityTransformation
