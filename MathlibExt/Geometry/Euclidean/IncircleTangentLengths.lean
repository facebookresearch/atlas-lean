/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Geometry.Euclidean.Incenter.Basic

import Mathlib.Analysis.Normed.Affine.Convex
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith

/-!
# Tangent lengths of a triangle's incircle

The two segments from a vertex to its adjacent incircle touchpoints have length equal to the
semiperimeter minus the length of the opposite side. The proof uses equal tangent lengths and
addition of distances along each side. It uses the existing insphere and its touchpoints and
works for a triangle in any real inner-product affine space, including in dimension two.

* Kiran S. Kedlaya, *Geometry Unbound*, version of 17 January 2006, Fact 7.2.1, p. 56.
-/

open scoped BigOperators

namespace Affine.Triangle

variable {V P : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [MetricSpace P]
  [NormedAddTorsor V P]

private theorem tangentDistances_eq (t : Triangle ℝ P) {i j k : Fin 3}
    (hij : i ≠ j) (hik : i ≠ k) :
    dist (t.points i) (t.touchpoint ∅ j) = dist (t.points i) (t.touchpoint ∅ k) := by
  have hm {a b : Fin 3} (h : a ≠ b) :
      t.points a ∈ affineSpan ℝ (Set.range (t.faceOpposite b).points) := by
    rw [Simplex.range_faceOpposite_points]
    exact mem_affineSpan ℝ (Set.mem_image_of_mem _ (by simpa using h))
  exact (t.isTangentAt_insphere_touchpoint j).dist_eq_of_mem_of_mem
    (t.isTangentAt_insphere_touchpoint k) (hm hij) (hm hik)

/-- **Tangent lengths of the incircle.** In a nondegenerate triangle `t`, the length of the
segment from vertex `i` to the incircle touchpoint on the side opposite `j`, for `i ≠ j`, is
the semiperimeter minus the length of the side opposite `i`. The index of a touchpoint names
its opposite vertex, so `j ≠ i` describes the two sides through vertex `i`. -/
public theorem dist_touchpoint_eq_semiperimeter_sub (t : Triangle ℝ P) (i j : Fin 3)
    (hij : i ≠ j) :
    dist (t.points i) (t.touchpoint ∅ j) =
      (∑ k : Fin 3, dist (t.points (k + 1)) (t.points (k + 2))) / 2 -
        dist (t.points (i + 1)) (t.points (i + 2)) := by
  let x := dist (t.points 0) (t.touchpoint ∅ 1)
  let y := dist (t.points 1) (t.touchpoint ∅ 2)
  let z := dist (t.points 2) (t.touchpoint ∅ 0)
  let a := dist (t.points 1) (t.points 2)
  let b := dist (t.points 2) (t.points 0)
  let c := dist (t.points 0) (t.points 1)
  have h₀ : y + z = a := by
    dsimp only [y, z, a]
    rw [tangentDistances_eq t (show (1 : Fin 3) ≠ 2 by decide) (by decide : (1 : Fin 3) ≠ 0),
      dist_comm (t.points 2) (t.touchpoint ∅ 0)]
    exact (t.sbtw_touchpoint_empty (i₁ := 1) (i₂ := 0) (i₃ := 2)
      (by decide) (by decide) (by decide)).wbtw.dist_add_dist
  have h₁ : z + x = b := by
    dsimp only [z, x, b]
    rw [tangentDistances_eq t (show (2 : Fin 3) ≠ 0 by decide) (by decide : (2 : Fin 3) ≠ 1),
      dist_comm (t.points 0) (t.touchpoint ∅ 1)]
    exact (t.sbtw_touchpoint_empty (i₁ := 2) (i₂ := 1) (i₃ := 0)
      (by decide) (by decide) (by decide)).wbtw.dist_add_dist
  have h₂ : x + y = c := by
    dsimp only [x, y, c]
    rw [tangentDistances_eq t (show (0 : Fin 3) ≠ 1 by decide) (by decide : (0 : Fin 3) ≠ 2),
      dist_comm (t.points 1) (t.touchpoint ∅ 2)]
    exact (t.sbtw_touchpoint_empty (i₁ := 0) (i₂ := 2) (i₃ := 1)
      (by decide) (by decide) (by decide)).wbtw.dist_add_dist
  have hi : ∀ k : Fin 3, k ≠ k + 1 := by decide
  rw [tangentDistances_eq t hij (hi i), Fin.sum_univ_three]
  fin_cases i
  · change x = (a + b + c) / 2 - a
    linarith
  · change y = (a + b + c) / 2 - b
    linarith
  · change z = (a + b + c) / 2 - c
    linarith

/-- In a nondegenerate triangle `t`, the semiperimeter minus the length of the side opposite
vertex `i` is positive: it is the distance from vertex `i` to either adjacent incircle
touchpoint, which is not that vertex. -/
public theorem semiperimeter_sub_opposite_pos (t : Triangle ℝ P) (i : Fin 3) :
    0 < (∑ k : Fin 3, dist (t.points (k + 1)) (t.points (k + 2))) / 2 -
      dist (t.points (i + 1)) (t.points (i + 2)) := by
  have hi : ∀ k : Fin 3, k ≠ k + 1 := by decide
  rw [← dist_touchpoint_eq_semiperimeter_sub t i (i + 1) (hi i)]
  exact dist_pos.mpr (t.touchpoint_empty_ne_point (i + 1) i).symm

end Affine.Triangle
