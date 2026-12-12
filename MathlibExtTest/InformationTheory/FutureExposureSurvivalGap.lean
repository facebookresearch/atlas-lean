/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.InformationTheory.FutureExposureSurvivalGap
import Mathlib.Tactic

open MeasureTheory Real Set InformationTheory

-- Equal unit rates give an apparent survival advantage of one half at log two.
example : let t := log 2
    (∫ x in Ioi t,exp (-x)*(1-exp (-x)))/(1/2)-
      (∫ x in Ioi t,exp (-x)*exp (-x))/(1/2)=1/2 := by
  intro t
  have h := (future_exposure_survival_gap 1 1 (by norm_num) (by norm_num)).2.2.2.2.1
  dsimp only [t]; norm_num [exp_neg] at h ⊢
  rw [exp_log (by norm_num : (0:ℝ)<2)] at h
  exact h.trans (by norm_num)
