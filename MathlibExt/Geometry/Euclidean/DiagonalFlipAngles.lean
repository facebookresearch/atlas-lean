/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Mathlib.Geometry.Euclidean.Angle.Unoriented.Affine

/-!
# The six angles along a triangulation diagonal

The minimum-angle test for a diagonal flip compares the two triangles along each diagonal of
one quadrilateral. Angles are Mathlib's unsigned Euclidean angles, in radians.
-/

@[expose] public section

namespace EuclideanGeometry

variable {V P : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [MetricSpace P]
  [NormedAddTorsor V P]

/-- The least of the three unsigned vertex angles of `abc`. -/
noncomputable def leastVertexAngle (a b c : P) : ℝ :=
  min (angle b a c) (min (angle a b c) (angle a c b))

/-- The minimum of the six angles in the triangles `abc` and `abd` sharing the edge `ab`. -/
noncomputable def diagonalMinAngle (a b c d : P) : ℝ :=
  min (leastVertexAngle a b c) (leastVertexAngle a b d)

/-- Reversing the shared edge does not change its six-angle score. -/
theorem diagonalMinAngle_swap_edge (a b c d : P) :
    diagonalMinAngle b a c d = diagonalMinAngle a b c d := by
  simp only [diagonalMinAngle, leastVertexAngle, angle_comm b c a, angle_comm b d a]
  ac_rfl

/-- Exchanging the two incident triangles does not change the score. -/
theorem diagonalMinAngle_swap_opposites (a b c d : P) :
    diagonalMinAngle a b d c = diagonalMinAngle a b c d :=
  min_comm _ _

end EuclideanGeometry
