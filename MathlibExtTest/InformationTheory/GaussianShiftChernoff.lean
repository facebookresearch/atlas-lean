/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import MathlibExt.InformationTheory.GaussianShiftChernoff

open InformationTheory Real MeasureTheory ProbabilityTheory Set

-- Moving from mean −1 to mean 1 at variance two gives Chernoff information 1/4 nat.
example : IsGreatest ((fun t : ℝ => -Real.log (∫ x : ℝ,
    gaussianPDFReal (-1) 2 x ^ (1 - t) * gaussianPDFReal 1 2 x ^ t)) '' Set.Icc 0 1) (1 / 4) := by
  have h := (gaussian_shift_chernoff (-1) 1 2 (by norm_num)).2.1
  norm_num at h
  exact h
