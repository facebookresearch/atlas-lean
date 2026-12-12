/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import MathlibExt.InformationTheory.GaussianWeightVariance

open InformationTheory MeasureTheory ProbabilityTheory

-- Equality in the variance threshold is on the nonintegrable side.
example : ¬ Integrable (fun x => (gaussianPDFReal 0 2 x / gaussianPDFReal 0 1 x)^2)
    (gaussianReal 0 1) := by
  rw [(gaussian_weight_variance 2 1 (by norm_num) (by norm_num)).2.1]
  norm_num
