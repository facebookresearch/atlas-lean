/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Geometry.Euclidean.RadialBarrier
import Mathlib.Tactic.NormNum

@[expose] public section

open EuclideanGeometry

-- On the real line a sphere consists of isolated points: its trace curvature is zero.
example : levelSetMeanCurvature (fun x : ℝ => ‖x‖ ^ 2) 3 = 0 := by
  rw [levelSetMeanCurvature_norm_sq (by norm_num)]
  simp

-- A proper subset of the sphere still realizes the radial distance.
example : Metric.infDist (3 : ℝ) {2} = 1 := by
  have h := infDist_of_radialProjection_mem (S := ({2} : Set ℝ)) (r := 2) (x := 3)
    (by norm_num) (by rintro y hy; obtain rfl := Set.mem_singleton_iff.mp hy; norm_num)
    (by norm_num [Real.norm_eq_abs, smul_eq_mul])
  exact h.trans (by norm_num [Real.norm_eq_abs])
