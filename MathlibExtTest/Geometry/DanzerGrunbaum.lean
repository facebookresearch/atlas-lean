/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Geometry.DanzerGrunbaum

open MathlibExt.Geometry.ObtuseAngleAmongPointsErdosProblem224Wanted

private def linePoint (a : ℝ) : EuclideanSpace ℝ (Fin 1) :=
  WithLp.toLp 2 (fun _ => a)

private theorem linePoint_injective : Function.Injective linePoint := by
  intro a b h
  simpa [linePoint] using congrArg (fun v : EuclideanSpace ℝ (Fin 1) => v 0) h

-- The middle of the three collinear points forms an angle of π, not π / 2.
example : EuclideanGeometry.angle (linePoint (-1)) (linePoint 0) (linePoint 1) = Real.pi := by
  have hmid : midpoint ℝ (linePoint (-1)) (linePoint 1) = linePoint 0 := by
    have hsum : linePoint (-1) + linePoint 1 = 0 := by
      ext i
      simp [linePoint]
    rw [midpoint_eq_smul_add, hsum, smul_zero]
    rfl
  rw [← hmid]
  exact EuclideanGeometry.angle_midpoint_eq_pi _ _ (linePoint_injective.ne (by norm_num))

-- The endpoints and centre really form a set of 2^1 + 1 different points.
example : ({linePoint (-1), linePoint 0, linePoint 1} : Finset _).card = 2 ^ 1 + 1 := by
  classical
  have h₁ : linePoint (-1) ≠ linePoint 0 := linePoint_injective.ne (by norm_num)
  have h₂ : linePoint (-1) ≠ linePoint 1 := linePoint_injective.ne (by norm_num)
  have h₃ : linePoint 0 ≠ linePoint 1 := linePoint_injective.ne (by norm_num)
  norm_num [Finset.card_insert_of_notMem, h₁, h₂, h₃]

-- The proof remains available with the original public proposition as its type.
example : obtuseAngleAmongTwoPowPlusOnePoints :=
  obtuseAngleAmongTwoPowPlusOnePoints_holds
