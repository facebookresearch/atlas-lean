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
* Boundary case: the positive constant rate `3` has Fisher information `0`.
* The measure with density `e^θ e^{-e^θ x}` on `(0, ∞)` is `expMeasure (e^θ)`, a probability
  measure; so is the one for the positive constant rate `3`; and for the negative constant rate
  `-1` the measure is `expMeasure (-1)` (both are the zero measure).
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

-- The positive constant rate `3` carries no information.
example (θ : ℝ) :
    fisherInformation (volume.restrict (Ioi 0)) (fun _ x => 3 * exp (-(3 * x))) θ = 0 := by
  rw [fisherInformation_exponential (r := fun _ => 3) (hasDerivAt_const θ 3) (by norm_num)]
  norm_num

-- The measure with density `e^θ e^{-e^θ x}` is `expMeasure (e^θ)`, a probability measure.
example (θ : ℝ) :
    lawOf (volume.restrict (Ioi 0)) (fun θ x => exp θ * exp (-(exp θ * x))) θ =
      ProbabilityTheory.expMeasure (exp θ) :=
  lawOf_exponential_eq_expMeasure exp θ

example (θ : ℝ) :
    IsProbabilityMeasure
      (lawOf (volume.restrict (Ioi 0)) (fun θ x => exp θ * exp (-(exp θ * x))) θ) := by
  rw [lawOf_exponential_eq_expMeasure exp θ]
  exact ProbabilityTheory.isProbabilityMeasure_expMeasure (exp_pos θ)

-- A positive constant rate (here `3`) gives a probability law as well.
example (θ : ℝ) :
    IsProbabilityMeasure (lawOf (volume.restrict (Ioi 0)) (fun _ x => 3 * exp (-(3 * x))) θ) := by
  rw [lawOf_exponential_eq_expMeasure (fun _ => 3) θ]
  exact ProbabilityTheory.isProbabilityMeasure_expMeasure (by norm_num)

-- The identification needs no sign condition: for the negative constant rate `-1` both sides
-- are the zero measure.
example (θ : ℝ) :
    lawOf (volume.restrict (Ioi 0)) (fun _ x => -1 * exp (-(-1 * x))) θ =
      ProbabilityTheory.expMeasure (-1) :=
  lawOf_exponential_eq_expMeasure (fun _ => -1) θ

end FisherInformationExponentialTest
