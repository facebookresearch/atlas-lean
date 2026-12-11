/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import MathlibExt.InformationTheory.CommonBackgroundKlCurvature

open InformationTheory Finset Real

-- Opposite point masses need not dominate one another. At a fair background the curvature is 4.
example := by
  let q := fun _ : Bool => (1/2:ℝ)
  let p := fun b : Bool => if b then (1:ℝ) else 0
  let r := fun b : Bool => if b then (0:ℝ) else 1
  have h := (common_background_kl_curvature q p r (by intro b; norm_num [q])
    (by intro b; cases b <;> norm_num [p]) (by intro b; cases b <;> norm_num [r])
    (by norm_num [q]) (by norm_num [p]) (by norm_num [r])).2.2.1
  norm_num [q, p, r, Fintype.sum_bool] at h
  exact h
