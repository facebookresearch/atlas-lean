/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.InformationTheory.GaussianPearsonVarianceThreshold
import Mathlib.Tactic.NormNum

open ProbabilityTheory
open scoped ENNReal NNReal
open MathlibExt.InformationTheory.RenyiDivergence (renyiMoment)

example :
    renyiMoment (gaussianReal 1 (3/2 : ℝ≥0)) (gaussianReal 0 1) 2 =
      ENNReal.ofReal (Real.exp 2 / Real.sqrt (3/4)) := by
  have h := InformationTheory.gaussian_pearson_variance_threshold 1
    (v := (3/2 : ℝ≥0)) (by norm_num)
  norm_num at h ⊢
  exact h

example : renyiMoment (gaussianReal 0 2) (gaussianReal 0 1) 2 = ⊤ := by
  simpa using InformationTheory.gaussian_pearson_variance_threshold 0
    (v := 2) (by norm_num)

example : renyiMoment (gaussianReal (-3) 4) (gaussianReal 0 1) 2 = ⊤ := by
  have h := InformationTheory.gaussian_pearson_variance_threshold (-3)
    (v := 4) (by norm_num)
  norm_num at h
  exact h
