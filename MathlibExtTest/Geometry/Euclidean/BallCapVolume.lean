/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import MathlibExt.Geometry.Euclidean.BallCapVolume

open Metric MeasureTheory Set
open scoped RealInnerProductSpace

-- Cutting the ball through the origin gives the dimension-independent factor one half.
example {n : ℕ} (u : EuclideanSpace ℝ (Fin n)) (hu : ‖u‖ = 1) :
    volume.real (closedBall 0 1 ∩ {x | 0 < ⟪u, x⟫_ℝ}) /
        volume.real (closedBall (0 : EuclideanSpace ℝ (Fin n)) 1) ≤ 1 / 2 := by
  simpa using InnerProductSpace.unitBall_cap_volume_ratio_le volume u hu
    (h := 0) (by norm_num) (by norm_num)
