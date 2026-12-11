/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Complexity.QuantileBandCdfEquivalence
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Linarith

open MathlibExt.Probability Finset
open scoped BigOperators

open Set MeasureTheory ProbabilityTheory

example (μ : Measure ℝ) [IsProbabilityMeasure μ] (e : ℝ) (he : e ∈ Ico (0 : ℝ) 1)
    (small : e < 1/2) (h : ∀ x, |cdf μ x-cdf (gaussianReal 0 1) x| ≤ e) :
    cdfQuantile μ (1/2) ∈ Icc (cdfQuantile (gaussianReal 0 1) (1/2-e))
      (cdfQuantile (gaussianReal 0 1) (1/2+e)) :=
  (quantile_band_cdf_equivalence μ (gaussianReal 0 1) e he).2 h _ ⟨small,by linarith⟩
