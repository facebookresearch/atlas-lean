/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Probability.Statistics.FisherInformationExponential
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import Mathlib.Tactic.NormNum

/-! # Checks for the Fisher information of exponential laws with a varying rate

* The rate `r θ = θ` at `θ = 2` (the rate parametrization of the exponential law) has Fisher
  information `(1 / 2)²`; the rate `r θ = e^θ` has Fisher information `1` at every `θ`.
* Boundary case: a constant rate has Fisher information `0`.
* The density `e^{-x}` on `(0, ∞)` gives a probability measure, and `2 e^{-x}` does not.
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

-- `2 e^{-x}` integrates to `2` on `(0, ∞)`, so it is no probability density.
example : ¬IsProbabilityMeasure
    (lawOf (volume.restrict (Ioi 0)) (fun (_ : Unit) x => 2 * exp (-x)) ()) := by
  have hint : IntegrableOn (fun x : ℝ => 2 * exp (-x)) (Ioi 0) :=
    (integrableOn_exp_neg_Ioi 0).const_mul 2
  rw [isProbabilityMeasure_lawOf_iff (p := fun (_ : Unit) x => 2 * exp (-x)) hint
    (ae_of_all _ fun x => by positivity), integral_const_mul, integral_exp_neg_Ioi_zero]
  norm_num

end FisherInformationExponentialTest
