/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import Domains.Physics.ParallaxDistance
import Mathlib.Tactic.FinCases

/-! # Tests for the distance from a symmetric parallax baseline -/

open Real EuclideanGeometry WantedExt.Physics

-- The statement, with its exact type.
example {b d : ℝ} (hb : 0 < b) (hd : 0 < d)
    (A B S : EuclideanSpace ℝ (Fin 3)) (hAB : dist A B = 2 * b) (hS : dist S A = dist S B)
    (hSM : dist S (midpoint ℝ A B) = d) :
    let p : ℝ := ∠ A S B / 2
    0 < p ∧ p < π / 2 ∧ p = arctan (b / d) ∧ d = b / tan p :=
  parallax_distance hb hd A B S hAB hS hSM

/-- The baseline from `(-1, 0, 0)` to `(1, 0, 0)` and the source `(0, 1, 0)`: the two lines of
sight meet at a right angle, so the parallax angle is `π / 4`. -/
example : ∠ (!₂[-1, 0, 0] : EuclideanSpace ℝ (Fin 3)) !₂[0, 1, 0] !₂[1, 0, 0] = π / 2 := by
  have hm : midpoint ℝ (!₂[-1, 0, 0] : EuclideanSpace ℝ (Fin 3)) !₂[1, 0, 0] = !₂[0, 0, 0] := by
    ext i
    fin_cases i <;> simp [midpoint_eq_smul_add]
  obtain ⟨-, -, hp, -⟩ := parallax_distance (b := 1) (d := 1) one_pos one_pos
    !₂[-1, 0, 0] !₂[1, 0, 0] !₂[0, 1, 0]
    (by rw [EuclideanSpace.dist_eq]; simp [Fin.sum_univ_three]; norm_num [Real.dist_eq])
    (by rw [EuclideanSpace.dist_eq, EuclideanSpace.dist_eq]; simp [Fin.sum_univ_three])
    (by rw [hm, EuclideanSpace.dist_eq]; simp [Fin.sum_univ_three])
  rw [div_one, arctan_one] at hp
  linarith

/-- In the plane, the same configuration through the general form: a source at height `1` above
the midpoint of a baseline of length `2` sees it under a right angle. -/
example : ∠ (!₂[-1, 0] : EuclideanSpace ℝ (Fin 2)) !₂[0, 1] !₂[1, 0] = π / 2 := by
  have hm : midpoint ℝ (!₂[-1, 0] : EuclideanSpace ℝ (Fin 2)) !₂[1, 0] = !₂[0, 0] := by
    ext i
    fin_cases i <;> simp [midpoint_eq_smul_add]
  rw [parallax_angle_eq_two_mul_arctan (b := 1) (d := 1) one_pos
    (by rw [EuclideanSpace.dist_eq]; simp [Fin.sum_univ_two]; norm_num [Real.dist_eq])
    (by rw [EuclideanSpace.dist_eq, EuclideanSpace.dist_eq]; simp [Fin.sum_univ_two])
    (by rw [hm, EuclideanSpace.dist_eq]; simp [Fin.sum_univ_two]), div_one, arctan_one]
  ring
