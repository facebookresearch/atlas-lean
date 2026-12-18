/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import MathlibExt.InformationTheory.DensityFloorRiskReduction

-- Construct a clean-sample estimator from the constant zero estimator at uniform reference.
example := InformationTheory.density_floor_risk_reduction 2 (fun _ : Bool => (1:ℝ)/2)
  (by norm_num) (by norm_num) (fun _ _ => 0)
