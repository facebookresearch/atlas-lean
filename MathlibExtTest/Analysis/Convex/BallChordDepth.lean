/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import MathlibExt.Analysis.Convex.BallChordDepth
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Analysis.Normed.Module.Convex

open Set Metric AffineMap BallChordDepth

-- Jiří Lebl, Basic Analysis II, v6.3, §8.1, Exercise 8.1.1, p. 18, https://www.jirka.org/ra/.
-- Use the Euclidean metric on the coordinate space and the open ball asked for by the exercise.
example {n : ℕ} (c : EuclideanSpace ℝ (Fin n)) {R : ℝ} (_hR : 0 < R) :
    Convex ℝ (ball c R) := convex_ball c R

-- At the midpoint of a unit-disk chord of length at least √3 the exact clearance is 1/2.
-- In particular 0.6 fails for some chord, not merely for a different choice of radius.
example : (∀ x ∈ closedBall (0 : ℂ) 1, ∀ y ∈ closedBall (0 : ℂ) 1, Real.sqrt 3 ≤ dist x y →
      closedBall (lineMap x y (1 / 2 : ℝ)) (1 / 2) ⊆ closedBall 0 1) ∧
    ¬ ∀ x ∈ closedBall (0 : ℂ) 1, ∀ y ∈ closedBall (0 : ℂ) 1, Real.sqrt 3 ≤ dist x y →
      closedBall (lineMap x y (1 / 2 : ℝ)) (3 / 5) ⊆ closedBall 0 1 := by
  have H := sharp_clearance (R := 1) (d := Real.sqrt 3) (t := 1 / 2) zero_le_one
    (Real.sqrt_nonneg _) (by apply Real.sqrt_le_iff.mpr; norm_num) (by constructor <;> norm_num)
  have h : 1 - Real.sqrt (1 ^ 2 - 1 / 2 * (1 - 1 / 2) * Real.sqrt 3 ^ 2) = 1 / 2 := by
    rw [Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 3)]
    rw [show (1 : ℝ) ^ 2 - 1 / 2 * (1 - 1 / 2) * 3 = (1 / 2 : ℝ) ^ 2 by norm_num,
      Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 1 / 2)]; norm_num
  rw [h] at H
  exact ⟨H.1.2, fun hbad => (by norm_num : ¬ (3 / 5 : ℝ) ≤ 1 / 2) (H.2 ⟨by norm_num, hbad⟩)⟩

-- The equality criterion needs an interior parameter: at t=0 only the first endpoint matters.
example : dist (0 : ℝ) (lineMap (1 : ℝ) 0 (0 : ℝ)) = 1 ∧ (0 : ℝ) ∉ sphere (0 : ℝ) 1 := by
  norm_num

example {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] {c x y : E} {R t : ℝ}
    (hx : x ∈ sphere c R) (hy : y ∈ sphere c R) (ht : t ∈ Ioo 0 1) :
    dist c (lineMap x y t) = Real.sqrt (R ^ 2 - t * (1 - t) * dist x y ^ 2) :=
  (equality_iff (sphere_subset_closedBall hx) (sphere_subset_closedBall hy) ht).mpr ⟨hx, hy⟩

example {R : ℝ} (hR : 0 ≤ R) {x y : ℂ} (hx : x ∈ closedBall 0 R) (hy : y ∈ closedBall 0 R)
    (hxy : dist x y = 2 * R) : closedBall (lineMap x y (1 / 2 : ℝ)) R ⊆ closedBall 0 R := by
  have H := (sharp_clearance hR (d := 2 * R) (t := 1 / 2) (by positivity) le_rfl
    (by constructor <;> norm_num)).1.2 x hx y hy hxy.ge
  rw [show R ^ 2 - 1 / 2 * (1 - 1 / 2) * (2 * R) ^ 2 = 0 by ring, Real.sqrt_zero, sub_zero] at H
  exact H
