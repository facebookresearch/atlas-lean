/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Batteries.Util.ProofWanted
public import MathlibExt.Probability.MartingaleTransportPlans

@[expose] public section

open MeasureTheory
open WantedExt.Probability.MartingaleTransportPlans (martingaleTransportPlans)

namespace WantedExt.MeasureTheory.LeftMonotoneMartingaleTransportPlansWanted

/-- **Left-monotone martingale transport plans.** For Borel probability measures $\mu, \nu$ on
$\mathbb{R}$ with finite first moments, the set consists exactly of the martingale transport
plans $\pi$ from $\mu$ to $\nu$ admitting a Borel set
$\Gamma \subseteq \mathbb{R} \times \mathbb{R}$ with $\pi(\Gamma) = 1$ and no three points
$(x, y^-), (x, y^+), (x', y') \in \Gamma$ satisfying
$x < x'$ and $y^- < y' < y^+$.

Source: M. Beiglböck and N. Juillet, *On a problem of optimal transport under marginal
martingale constraints*, The Annals of Probability 44(1):42–106 (2016), Definition 1.4,
https://doi.org/10.1214/14-AOP966. -/
def_wanted leftMonotoneMartingaleTransportPlans
    (μ ν : Measure ℝ) [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
    (hμ : Integrable (fun x : ℝ => x) μ) (hν : Integrable (fun y : ℝ => y) ν) :
    {plans : Set (Measure (ℝ × ℝ)) //
      plans = {π | π ∈ (martingaleTransportPlans μ ν hμ hν).val ∧
        ∃ Γ : Set (ℝ × ℝ), MeasurableSet Γ ∧ π Γ = 1 ∧
          ∀ x yMinus yPlus x' y' : ℝ,
            (x, yMinus) ∈ Γ → (x, yPlus) ∈ Γ → (x', y') ∈ Γ →
              ¬ (x < x' ∧ yMinus < y' ∧ y' < yPlus)}}

end WantedExt.MeasureTheory.LeftMonotoneMartingaleTransportPlansWanted
