/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Batteries.Util.ProofWanted
public import MathlibExt.Probability.TotalExpectation

open MeasureTheory ProbabilityTheory

namespace MathlibExt.ComputerScience.ScoreBinMixture

/-- **Event probability within a score bin as a mixture over sites.** For a binary label
(`true` represents `1`), a finite-range site and a finite-range score taking values in `[0,1]`, and
a positive-mass score bin, the conditional event probability is the sum of the within-bin site
weights times the site-and-bin conditional event rates. The index `I` contains exactly the
positive-mass joint cells, so the rates `r` are indexed only by those cells. The measurable event,
site fibres, and score supply the standard measurability conditions for the law of total
probability.

Source: H. Pishro-Nik, *Introduction to Probability, Statistics, and Random Processes*
(2014), §1.4.2, “Law of Total Probability”, applied under the conditional law of the score bin.
https://www.probabilitycourse.com/chapter1/1_4_2_total_probability.php

Source: J. Vaicenavicius et al., *Evaluating model calibration in classification*
(2019), §3.1, equation (4), for the conditional-label interpretation of calibration.
https://proceedings.mlr.press/v89/vaicenavicius19a/vaicenavicius19a.pdf -/
public theorem_wanted event_probability_eq_sum_site_weight_mul_rate
    {Ω Γ : Type*} [MeasurableSpace Ω] (Q : Measure Ω) [IsProbabilityMeasure Q]
    (Y : Ω → Bool) (G : Ω → Γ) (S : Ω → ℝ)
    (hY : MeasurableSet {ω | Y ω = true})
    (hG : ∀ g, MeasurableSet {ω | G ω = g}) (hS : Measurable S)
    (hGfinite : (Set.range G).Finite) (hSfinite : (Set.range S).Finite)
    (hSbounds : ∀ ω, S ω ∈ Set.Icc (0 : ℝ) 1)
    (s : ℝ) (hs : 0 < Q {ω | S ω = s})
    (I : Finset Γ) (hI : ∀ g, g ∈ I ↔ 0 < Q {ω | G ω = g ∧ S ω = s}) :
    let w : I → ℝ := fun g => (Q[|{ω | S ω = s}]).real {ω | G ω = g.1}
    let r : I → ℝ := fun g =>
      (Q[|{ω | G ω = g.1 ∧ S ω = s}]).real {ω | Y ω = true}
    (Q[|{ω | S ω = s}]).real {ω | Y ω = true} = ∑ g : I, w g * r g

end MathlibExt.ComputerScience.ScoreBinMixture
