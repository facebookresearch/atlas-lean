/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Batteries.Util.ProofWanted
public import MathlibExt.MeasureTheory.OptimalTransport.MongeKantorovich
public import MathlibExt.Probability.RegularConditionalDistribution

open MeasureTheory ProbabilityTheory

namespace WantedExt.Probability.MartingaleTransportPlans

/-- For probability measures `μ` and `ν` on `ℝ` with finite first moments, the set
`Π_M(μ, ν)` consists of their couplings `π` admitting a regular conditional distribution
`κ` of the second coordinate given the first such that, for `μ`-almost every `x`,
`κ x` has finite first moment and its mean is `x`. Finite first moments are expressed
by integrability of the real identity function, whose norm is absolute value.

Source: M. Beiglböck and N. Juillet, "On a problem of optimal transport under marginal
martingale constraints", *The Annals of Probability* 44(1):42–106, 2016, §1.1,
https://doi.org/10.1214/14-AOP966. -/
public def_wanted martingaleTransportPlans
    (μ ν : Measure ℝ) [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
    (hμ : Integrable (fun x : ℝ => x) μ) (hν : Integrable (fun y : ℝ => y) ν) :
    {plans : Set (Measure (ℝ × ℝ)) //
      plans = {π | π ∈ MathlibExt.Analysis.OptimalTransportWanted.Analysis.Couplings μ ν ∧
        ∃ κ : Kernel ℝ ℝ,
          IsRegularConditionalDistribution κ Prod.snd Prod.fst π ∧
          ∀ᵐ x ∂μ, Integrable (fun y : ℝ => y) (κ x) ∧ (∫ y, y ∂(κ x)) = x}}

end WantedExt.Probability.MartingaleTransportPlans
