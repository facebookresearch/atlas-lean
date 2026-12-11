/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import Domains.Biology.PopulationDynamics.StepSelectionTimeAggregation

open StepSelection ProbabilityTheory

-- Opposite sides of the affine zero: this is a signed density.
example : step (fun x => x) 1 1 (-1) < 0 := by
  simp [step, normalizer, integral_id_gaussianReal, gaussianPDFReal_pos 1 1 (-1) one_ne_zero]

-- Three steps with a nonconstant, strictly positive habitat weight.
example (y x : ℝ) : successive (step (fun z => 2 * Real.exp (z + 3)) 1) 2 y x =
    step (fun z => 2 * Real.exp (z + 3)) 3 y x := by
  simpa [mul_pow, NNReal.sq_sqrt] using
    exponential_aggregation (C := 2) (by norm_num) 1 3 (σ := 1) one_ne_zero 2 y x
