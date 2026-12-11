/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Probability.BranchingProcess.ReproductionTransform

@[expose] public section

open AgeDependentBranching MeasureTheory

private def twin : LifeMark := (⟨1, by norm_num⟩, 2)

example : reproductionTransform (Measure.dirac twin) (Real.log 2) = 1 := by
  simp [reproductionTransform, twin, Real.exp_neg, Real.exp_log (by norm_num : (0 : ℝ) < 2)]
  <;> norm_num

example (s : ℝ) : reproductionTransform (Measure.dirac (⟨1, by norm_num⟩, 0)) s = 0 := by
  simp [reproductionTransform]
