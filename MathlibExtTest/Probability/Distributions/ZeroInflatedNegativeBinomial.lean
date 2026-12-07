/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Probability.Distributions.ZeroInflatedNegativeBinomial
import Mathlib.Tactic.NormNum

/-! # Checks for zero-inflated negative binomial atoms and moments -/

noncomputable section

namespace MathlibExtTest.Probability.Distributions.ZeroInflatedNegativeBinomial

open ProbabilityTheory MeasureTheory
open scoped unitInterval

private def half : I := ⟨1 / 2, by constructor <;> norm_num⟩

-- With NB mean 1, inverse dispersion 1 and dropout probability 1/2, the observed zero mass is 3/4.
private theorem observedZero : (zinbMeasure half 1 1).real {0} = 3 / 4 := by
  rw [zinbMeasure_real_zero half (by norm_num) (by norm_num)]
  norm_num [half]

-- At NB mean 1 and dropout probability 1/2, changing inverse dispersion from 1 to 2 changes
-- the observed zero mass from 3/4 to 13/18. At mean zero or certain dropout it stays one.
private theorem shiftedDispersion : (zinbMeasure half 2 1).real {0} = 13 / 18 := by
  rw [zinbMeasure_real_zero half (by norm_num) (by norm_num)]
  norm_num [half, Real.rpow_two]

private theorem fractionalSizeVariance :
    variance (fun k : ℕ => (k : ℝ)) (zinbMeasure half (1 / 2) 2) = 6 := by
  rw [variance_zinbMeasure half (by norm_num) (by norm_num)]
  norm_num [half]

private theorem zeroMean : zinbMeasure half (1 / 2) 0 = Measure.dirac 0 :=
  zinbMeasure_mean_zero _ (by norm_num)

-- At positive real size and nonnegative NB mean, a closed gate yields the NB law,
-- and certain dropout gives a point mass at zero.
private theorem gateEndpoints {θ μ : ℝ} (hθ : 0 < θ) (hμ : 0 ≤ μ) :
    zinbMeasure 0 θ μ = negBinomialMeasure θ μ ∧ zinbMeasure 1 θ μ = Measure.dirac 0 :=
  ⟨zinbMeasure_no_dropout hθ hμ, zinbMeasure_certain_dropout hθ hμ⟩

end MathlibExtTest.Probability.Distributions.ZeroInflatedNegativeBinomial

end
