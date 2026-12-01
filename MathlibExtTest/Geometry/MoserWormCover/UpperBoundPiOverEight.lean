/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Geometry.MoserWormCover.HalfSemidisk

/-! # Tests for the π/8 upper bound on the convex worm cover constant -/

open MeasureTheory
open MoserConvexWormCoverConstant

-- Two copies of the radius-1/2 semidisk have the area of the full radius-1/2 disk.
-- Compute the two areas separately using the semidisk and closed-ball formulas.
example : volume halfSemidisk + volume halfSemidisk =
    volume (Metric.closedBall (0 : ℂ) (1 / 2)) := by
  have hsemi : volume halfSemidisk + volume halfSemidisk = ENNReal.ofReal (Real.pi / 4) := by
    rw [halfSemidisk_volume, ← ENNReal.ofReal_add (by positivity) (by positivity)]
    congr 1
    ring
  have hdisk : volume (Metric.closedBall (0 : ℂ) (1 / 2)) = ENNReal.ofReal (Real.pi / 4) := by
    rw [Complex.volume_closedBall, ← NNReal.coe_real_pi, ← ENNReal.ofReal_coe_nnreal,
      ← ENNReal.ofReal_pow (by norm_num : (0 : ℝ) ≤ 1 / 2),
      ← ENNReal.ofReal_mul (by norm_num : (0 : ℝ) ≤ (1 / 2 : ℝ) ^ 2)]
    congr 1
    rw [NNReal.coe_real_pi]
    ring
  exact hsemi.trans hdisk.symm

example : upperBoundPiOverEight := upperBoundPiOverEight_holds
