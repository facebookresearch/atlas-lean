/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Complexity.GaussianLocationScaleTransport
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Linarith

open MathlibExt.Probability Finset
open scoped BigOperators

open MeasureTheory ProbabilityTheory Filter

example {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω) [IsProbabilityMeasure μ]
    (Z W : Ω → ℝ) (hz : HasLaw Z (gaussianReal 0 1) μ) (hw : HasLaw W (gaussianReal 0 1) μ)
    (ne : ¬ Z=ᵐ[μ] W) : 0 < ∫ ω,(Z ω-W ω)^2 ∂μ := by
  have h := gaussian_location_scale_transport μ Z W hz hw 0 0 1 1 (by norm_num) (by norm_num)
  have e := lt_of_le_of_ne h.2.2.1 (fun eq => ne (h.2.2.2.mp eq.symm))
  simpa using e
