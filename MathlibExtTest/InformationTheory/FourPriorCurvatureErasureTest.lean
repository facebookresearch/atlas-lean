/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.InformationTheory.FourPriorCurvatureErasureTest
import Mathlib.Tactic

open InformationTheory

-- Three moving cells with distinct likelihood-ratio slopes cannot fake the quadratic
-- profile even at the four priors 0, 1/3, 2/3, 1.
example : let J := fun r : ℝ =>
      (1/6)^2/((1/6)*(r+1))+(1/12)^2/((1/12)*(r+2))+(-1/4)^2/((-1/4)*(r-8/3))
    1/J 1-3/J (2/3)+3/J (1/3)-1/J 0≠0 := by
  intro J
  have h := four_prior_curvature_erasure_test (1/6) (1/12) (-1/4) (-1) (-2) (8/3) 0 (1/3)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by intro i; fin_cases i <;> norm_num)
  convert h using 1; norm_num [J]
