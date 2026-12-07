/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Probability.Statistics.LinearModel.AffineMMSEGaussianSquare
import Mathlib.Tactic.NormNum

/-! # Exact risk and conditional mean for the Gaussian-square counterexample -/

open MeasureTheory ProbabilityTheory
open WantedExt.Probability.AffineMinimumMeanSquareError

-- The constant-one fit has error 2; adding a unit slope strictly increases the error.
example :
    (∫ y : ℝ, (y ^ 2 - 1) ^ 2 ∂gaussianReal 0 1) = 2 ∧
    (∫ y : ℝ, (y ^ 2 - (y + 1)) ^ 2 ∂gaussianReal 0 1) = 3 := by
  have h0 := gaussianSquareAffineCounterexample.1 0 1
  have h1 := gaussianSquareAffineCounterexample.1 1 1
  norm_num [id] at h0 h1
  exact ⟨h0, h1⟩

-- Conditioning on the actual observation does not give the optimal affine constant.
example : ¬ (condExp (MeasurableSpace.comap (id : ℝ → ℝ) inferInstance) (gaussianReal 0 1)
    (fun y : ℝ => y ^ 2) =ᵐ[gaussianReal 0 1] fun _ => (1 : ℝ)) := by
  intro h
  exact gaussianSquareAffineCounterexample.2.2
    (gaussianSquareAffineCounterexample.2.1.symm.trans h)
