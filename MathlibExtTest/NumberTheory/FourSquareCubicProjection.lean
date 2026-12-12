/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.NumberTheory.FourSquareCubicProjection
import Mathlib.Tactic.NormNum

-- The cubic's tangent direction is not the projection of any affine progression.
example : ¬ ∃ d : ℚ, (d+3)^2 + (d+1)^2 = 2*(d+2)^2 ∧ (d+2)^2+d^2 = 2*(d+1)^2 := by
  rw [Rat.fourSquare_projection_iff]; norm_num
