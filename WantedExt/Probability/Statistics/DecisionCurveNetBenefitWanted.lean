/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Batteries.Util.ProofWanted
public import Mathlib.MeasureTheory.Measure.WithDensity
public import Mathlib.Order.Interval.Set.Basic
public import Mathlib.Probability.Kernel.Basic
public import MathlibExt.Probability.Decision.BinaryCostAdapter

/-! # Decision-curve net benefit -/

@[expose] public section

namespace WantedExt.Probability.Statistics.DecisionCurveNetBenefitWanted

open MeasureTheory ProbabilityTheory

noncomputable def prevalence {Ω : Type*} [MeasurableSpace Ω]
    (P : Measure Ω) (D : Ω → Bool) : ℝ :=
  (P {ω | D ω = true}).toReal

noncomputable def truePositiveRate {Ω : Type*} [MeasurableSpace Ω]
    (P : Measure Ω) (D Dhat : Ω → Bool) (π : ℝ) : ℝ :=
  (P {ω | Dhat ω = true ∧ D ω = true}).toReal / π

noncomputable def falsePositiveRate {Ω : Type*} [MeasurableSpace Ω]
    (P : Measure Ω) (D Dhat : Ω → Bool) (π : ℝ) : ℝ :=
  (P {ω | Dhat ω = true ∧ D ω = false}).toReal / (1 - π)

/-- **Vickers–Elkin net benefit.** Let `D` be a measurable binary disease-state random variable
with prevalence `π = P(D = 1) ∈ (0, 1)`, and let `Dhat` be a measurable binary decision rule
(`Dhat = 1` denotes intervention), with sensitivity `TPR = P(Dhat = 1 | D = 1)` and
false-positive rate `FPR = P(Dhat = 1 | D = 0)`. For a threshold probability `pt ∈ (0, 1)`
with harm-to-benefit odds `w(pt) = pt / (1 - pt)`, the net benefit of `Dhat` at `pt` is
`NB(Dhat; pt) = P(Dhat = 1, D = 1) - P(Dhat = 1, D = 0) * (pt / (1 - pt))` with
probabilities read as real numbers, equivalently
`π * TPR - (1 - π) * FPR * (pt / (1 - pt))`, both equalities carried in the subtype below.
The wanted object is this function `pt ↦ NB(Dhat; pt)`; it evaluates rules such as
`MathlibExt.Probability.Decision.BinaryCostAdapter.binaryCostRule` on a common clinical
utility scale, and plotting it alongside the treat-none and treat-all reference values
`netBenefitTreatNone` and `netBenefitTreatAll` (the instances at `Dhat = fun _ => false`
and `Dhat = fun _ => true`) gives the decision curve of `Dhat`.

Sources: A. J. Vickers and E. B. Elkin, "Decision curve analysis: a novel method for
evaluating prediction models", Medical Decision Making 26(6) (2006), 565–574,
https://doi.org/10.1177/0272989X06295361; A. J. Vickers, B. Van Calster, and
E. W. Steyerberg, "Net benefit approaches to the evaluation of prediction models, molecular
markers, and diagnostic tests", BMJ 352 (2016), i6, https://doi.org/10.1136/bmj.i6. -/
public def_wanted netBenefit {Ω : Type*} [MeasurableSpace Ω]
    (P : Measure Ω) [IsProbabilityMeasure P]
    (D Dhat : Ω → Bool) (hD : Measurable D) (hDhat : Measurable Dhat)
    (π : ℝ) (hπ : π = prevalence P D) (hπ01 : π ∈ Set.Ioo 0 1) :
    { f : (pt : ℝ) → pt ∈ Set.Ioo 0 1 → ℝ //
      ∀ (pt : ℝ) (hpt : pt ∈ Set.Ioo 0 1),
        f pt hpt = (P {ω | Dhat ω = true ∧ D ω = true}).toReal
          - (P {ω | Dhat ω = true ∧ D ω = false}).toReal * (pt / (1 - pt))
        ∧ f pt hpt = π * truePositiveRate P D Dhat π
          - (1 - π) * falsePositiveRate P D Dhat π * (pt / (1 - pt)) }

def netBenefitTreatNone (_pt : ℝ) : ℝ := 0

noncomputable def netBenefitTreatAll (π pt : ℝ) : ℝ :=
  π - (1 - π) * (pt / (1 - pt))

end WantedExt.Probability.Statistics.DecisionCurveNetBenefitWanted
