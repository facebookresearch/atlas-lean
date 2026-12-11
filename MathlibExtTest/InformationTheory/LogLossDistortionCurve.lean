/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import MathlibExt.InformationTheory.LogLossDistortionCurve

open InformationTheory Real Finset

-- The hypotheses hold for a fair bit at zero budget.
example := log_loss_distortion_curve (fun _ : Bool => (1 : ℝ) / 2) (by norm_num) (by norm_num) 0
  (by norm_num)
