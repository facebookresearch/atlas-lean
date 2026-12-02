/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Geometry.Euclidean.TriangleShape

/-!
# Tests for shape parameters of triangles
-/

open MathlibExt.Complex Complex

-- The right isosceles triangle `0, 1, i` is counterclockwise, with shape parameter `i` at `0`.
example : IsCCW 0 1 I ∧ triangleShape 0 1 I = I := by
  refine ⟨by simp [IsCCW, signedArea2], by simp [triangleShape]⟩

-- Its angle at `0` is a right angle, read off from the argument of the shape parameter.
example : EuclideanGeometry.angle (1 : ℂ) 0 I = Real.pi / 2 := by
  have h : IsCCW 0 1 I := by simp [IsCCW, signedArea2]
  rw [angle_eq_arg_triangleShape h]
  simp [triangleShape]

-- The arguments of the three shape parameters of a counterclockwise triangle sum to `π` (the
-- complex form of the angle sum).
example {u v w : ℂ} (h : IsCCW u v w) :
    (triangleShape u v w).arg + (triangleShape v w u).arg + (triangleShape w u v).arg =
      Real.pi :=
  arg_add_arg_add_arg_eq_pi (triangleShape_im_pos h) (triangleShape_im_pos h.cyclic)
    (triangleShape_im_pos h.cyclic.cyclic)
    (triangleShape_prod h.ne h.cyclic.ne h.cyclic.cyclic.ne)

-- The relations between the shape parameters hold for any triangle with distinct vertices, for
-- instance the clockwise triangle `0, i, 1`.
example : triangleShape 0 I 1 * triangleShape I 1 0 * triangleShape 1 0 I = -1 :=
  triangleShape_prod (by simp) (by simp [Complex.ext_iff]) (by simp)

-- Twice the signed area of `0, 1, i` is `1`, the area form of `1` and `i`.
example : signedArea2 0 1 I = 1 := by simp [signedArea2]

-- The equilateral triangle `0, 1, 1/2 + (√3/2) i` has sides of length `1`.
example : ‖equilateralShape - 0‖ = 1 ∧ ‖equilateralShape - 1‖ = 1 :=
  ⟨by rw [sub_zero]; exact norm_equilateralShape, norm_equilateralShape_sub_one⟩

-- Every counterclockwise triangle is directly similar to a normalised one.
example {u v w : ℂ} (h : IsCCW u v w) :
    ∃ z : ℂ, 0 < z.im ∧ ‖z‖ ≤ 1 ∧ ‖z - 1‖ ≤ 1 ∧ ∃ k : ℂ, k ≠ 0 ∧
      ((v = u + k ∧ w = u + k * z) ∨ (w = v + k ∧ u = v + k * z) ∨
        (u = w + k ∧ v = w + k * z)) :=
  exists_similar_zero_one h

-- A triangle with angles `π/2, π/4, π/4` exists.
example : ∃ z : ℂ, IsCCW 0 1 z ∧ EuclideanGeometry.angle 1 0 z = Real.pi / 2 ∧
    EuclideanGeometry.angle z 1 0 = Real.pi / 4 ∧ EuclideanGeometry.angle 0 z 1 = Real.pi / 4 :=
  exists_triangle_with_angles (by positivity) (by positivity) (by positivity) (by ring)

-- Triangles related by an orientation-preserving similarity, here `x ↦ 2x + i`, have the same
-- shape parameters.
example (u v w : ℂ) : triangleShape (2 * u + I) (2 * v + I) (2 * w + I) = triangleShape u v w :=
  triangleShape_similarity 2 I u v w two_ne_zero
