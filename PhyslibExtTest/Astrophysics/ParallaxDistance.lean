/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import PhyslibExt.Astrophysics.ParallaxDistance
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import Mathlib.Data.Fin.VecNotation
import Mathlib.Tactic.FinCases

/-!
# Symmetric parallax checks

## 1. Nondegenerate baseline

The observers are at $(-2,0,0)$ and $(2,0,0)$ and the source is at $(0,1,0)$.
The half-angle has tangent $2$, whereas the half-angle itself is strictly less than $2$.
-/

open EuclideanGeometry Real

/-- A point in the $xy$-plane, embedded in the theorem's three-dimensional space. -/
private def point (x y : ℝ) : EuclideanSpace ℝ (Fin 3) := WithLp.toLp 2 ![x, y, 0]

private theorem dist_point (x y x' y' : ℝ) :
    dist (point x y) (point x' y') = √((x - x') ^ 2 + (y - y') ^ 2) := by
  rw [EuclideanSpace.dist_eq, Fin.sum_univ_three]
  simp [point, Real.dist_eq, sq_abs]

example :
    let θ := ∠ (point (-2) 0) (point 0 1) (point 2 0)
    π / 2 < θ ∧ 0 < θ / 2 ∧ θ / 2 < π / 2 ∧
      tan (θ / 2) = 2 ∧ (1 : ℝ) = 2 / tan (θ / 2) ∧ (1 : ℝ) < 2 / (θ / 2) := by
  have hAB : dist (point (-2) 0) (point 2 0) = 2 * 2 := by
    rw [dist_point, show ((-2 : ℝ) - 2) ^ 2 + (0 - 0) ^ 2 = 4 ^ 2 by norm_num,
      sqrt_sq (by norm_num : (0 : ℝ) ≤ 4)]
    norm_num
  have hS : dist (point 0 1) (point (-2) 0) = dist (point 0 1) (point 2 0) := by
    norm_num [dist_point]
  have hM : midpoint ℝ (point (-2) 0) (point 2 0) = point 0 0 := by
    rw [midpoint_eq_smul_add]
    ext i
    fin_cases i <;> norm_num [point]
  have hSM : dist (point 0 1) (midpoint ℝ (point (-2) 0) (point 2 0)) = 1 := by
    rw [hM, dist_point]
    norm_num
  dsimp only
  obtain ⟨hp, hpBound, hAngle, hDistance⟩ := WantedExt.Physics.parallax_distance
    (by norm_num : (0 : ℝ) < 2) (by norm_num : (0 : ℝ) < 1)
    (point (-2) 0) (point 2 0) (point 0 1) hAB hS hSM
  rw [div_one] at hAngle
  refine ⟨?_, hp, hpBound, ?_, hDistance, ?_⟩
  · have h : π / 4 < arctan 2 := by
      rw [← arctan_one]
      exact arctan_strictMono (by norm_num)
    linarith only [hAngle, h]
  · rw [hAngle, tan_arctan]
  · rw [one_lt_div hp, hAngle]
    exact arctan_lt_self (by norm_num)
