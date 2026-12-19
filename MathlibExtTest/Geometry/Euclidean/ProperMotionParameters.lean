/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Geometry.Euclidean.ProperMotionParameters

/-! # Regression tests for proper Euclidean displacement parameters -/

open MathlibExt.Geometry.Euclidean.ProperMotion
open Matrix Quaternion

-- The last coordinates really move the origin. This uses the affine isometry, not a surrogate.
example : displacement Pose.identity (EuclideanSpace.single 3 2) 0 =
    EuclideanSpace.single 0 2 := by
  rw [displacement_apply, Pose.identity]
  simp only [WithLp.ofLp_zero, Matrix.mulVec_zero, WithLp.toLp_zero, add_zero, zero_add]
  ext i
  fin_cases i <;> simp [translationIncrement, EuclideanSpace.single]

-- The first coordinate can encode a nonidentity proper rotation without a reflection.
example : (rotationMatrix Pose.identity (EuclideanSpace.single 0 1)).det = 1 :=
  (Matrix.mem_specialOrthogonalGroup_iff.mp (rotationMatrix_mem_specialOrthogonal _ _)).2
