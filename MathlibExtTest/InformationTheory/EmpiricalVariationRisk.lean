/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import MathlibExt.InformationTheory.EmpiricalVariationRisk

open InformationTheory Finset Real

-- One draw from a fair two-category law has empirical TV risk bounded by one half.
example := by
  have h := (empirical_variation_risk 1 (by decide) (fun _ : Bool => (1:ℝ)/2)
    (by norm_num) (by norm_num)).2
  norm_num at h
  exact h
