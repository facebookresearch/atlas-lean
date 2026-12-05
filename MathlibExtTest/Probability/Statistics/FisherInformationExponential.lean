/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Probability.Statistics.FisherInformationExponential
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Tactic.NormNum

/-! # Checks for the Fisher information of exponential laws with a varying rate

* The rate `r θ = θ` at `θ = 2` (the rate parametrization of the exponential law) has Fisher
  information `(1 / 2)²`; the rate `r θ = e^θ` has Fisher information `1` at every `θ`.
* Boundary case: a constant rate has Fisher information `0`.
* The densities `e^θ e^{-e^θ x}` and the constant-rate density `3 e^{-3x}` on `(0, ∞)` give
  probability measures.
-/

open MeasureTheory Set Real
open MathlibExt.Probability.Statistics.FisherInformation

namespace FisherInformationExponentialTest

-- The rate parametrization `r θ = θ`, at `θ = 2`.
example : fisherInformation (volume.restrict (Ioi 0)) (fun θ x => θ * exp (-(θ * x))) 2 =
    (1 / 2) ^ 2 :=
  fisherInformation_exponential (r := fun θ => θ) (hasDerivAt_id 2) two_pos

-- The rate `r θ = e^θ` has Fisher information `1` at every `θ`.
example (θ : ℝ) :
    fisherInformation (volume.restrict (Ioi 0)) (fun θ x => exp θ * exp (-(exp θ * x))) θ =
      1 := by
  rw [fisherInformation_exponential (hasDerivAt_exp θ) (exp_pos θ), div_self (exp_pos θ).ne',
    one_pow]

-- A constant rate carries no information.
example (θ : ℝ) :
    fisherInformation (volume.restrict (Ioi 0)) (fun _ x => 3 * exp (-(3 * x))) θ = 0 := by
  rw [fisherInformation_exponential (r := fun _ => 3) (hasDerivAt_const θ 3) (by norm_num)]
  norm_num

-- The exponential densities are probability densities.
example (θ : ℝ) :
    IsProbabilityMeasure
      (lawOf (volume.restrict (Ioi 0)) (fun θ x => exp θ * exp (-(exp θ * x))) θ) :=
  isProbabilityMeasure_lawOf_exponential (exp_pos θ)

-- A constant rate gives a probability law as well.
example (θ : ℝ) :
    IsProbabilityMeasure (lawOf (volume.restrict (Ioi 0)) (fun _ x => 3 * exp (-(3 * x))) θ) :=
  isProbabilityMeasure_lawOf_exponential (r := fun _ => 3) (by norm_num)

end FisherInformationExponentialTest
