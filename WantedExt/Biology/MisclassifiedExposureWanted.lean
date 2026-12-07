/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Batteries.Util.ProofWanted
public import Domains.Biology.Diagnostics.BinaryObservation
public import MathlibExt.Probability.Causality.Standardization

@[expose] public section

namespace WantedExt.Biology.MisclassifiedExposureWanted

open MeasureTheory ProbabilityTheory
open MathlibExt.Probability.Causality
open MathlibExt.Biology.Diagnostics.BinaryObservation

/-- Nondifferential recording of a binary exposure changes its mean-difference coefficient by
`βStar / β = p + n - 1` when `β ≠ 0`. The conditional means `m` and `mStar` are expectations
under the corresponding conditional measures; their differences are the exposure coefficients
in single-binary-covariate linear regressions with intercept.

Here `π`, `se`, and `sp` are prevalence, sensitivity, and specificity from the joint law of
`E` and `EStar`. Bayes' formula gives the predictive probabilities
`p = P(E = true | EStar = true) = ppv (π, se, sp)` and
`n = P(E = false | EStar = false) = ppv (1 - π, sp, se)`.
Both values of each binary variable have positive probability. The measurable random-variable
hypotheses make the conditioning events and outcome events measurable, as required by
`CondIndepDiscrete` and the finite-stratum integration prerequisites.

Source: ATLAS, "How a misclassified binary exposure changes a mean difference",
https://github.com/facebookresearch/atlas-lean. -/
public theorem_wanted meanDifference_ratio_eq_ppv_add_npv_sub_one
    {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω) [IsProbabilityMeasure μ]
    (E EStar : Ω → Bool) (Y : Ω → ℝ)
    (hE : Measurable E) (hEStar : Measurable EStar)
    (hY : Measurable Y) (hYi : Integrable Y μ)
    (hEpos : ∀ e : Bool, 0 < μ.real (E ⁻¹' {e}))
    (hEStarpos : ∀ j : Bool, 0 < μ.real (EStar ⁻¹' {j}))
    (hnd : CondIndepDiscrete μ (EStar ⁻¹' {true}) Y E) :
    let m := fun e : Bool => ∫ ω, Y ω ∂μ[|E ⁻¹' {e}]
    let mStar := fun j : Bool => ∫ ω, Y ω ∂μ[|EStar ⁻¹' {j}]
    let β := m true - m false
    let βStar := mStar true - mStar false
    let π := μ.real (E ⁻¹' {true})
    let se := propensity μ (EStar ⁻¹' {true}) E true
    let sp := propensity μ (EStar ⁻¹' {false}) E false
    let p := ppv (π, se, sp)
    let n := ppv (1 - π, sp, se)
    ∀ (hβ : β ≠ 0), βStar / β = p + n - 1

end WantedExt.Biology.MisclassifiedExposureWanted
