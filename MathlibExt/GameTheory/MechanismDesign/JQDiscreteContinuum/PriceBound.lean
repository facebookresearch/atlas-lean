/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.GameTheory.MechanismDesign.JQDiscreteContinuum.CurveP1Bound
public import MathlibExt.GameTheory.MechanismDesign.JQDiscreteContinuum.Lemma30

@[expose] public section

/-! # The discrete P1 objective under the price constraints

For the virtual objective of Jin, Lu, Qi, Tang and Xiao, *Tight Approximation Ratio of Anonymous
Pricing*, §5, the finite-price potential constraint pays for both tails in the preprocessing
estimate. Here the sale probability at a price includes ties. It must be less than one at
prices above one: otherwise real division by zero is not the paper's infinite potential.
-/

open Set MeasureTheory

namespace MathlibExt.GameTheory.MechanismDesign.JQDiscreteContinuum

open AnonymousPricingConstant RevenueCurveLaw

/-- For continuous concave revenue curves with nonnegative endpoints, if no buyer sells surely
at any price above one and the sum of buyer potentials there is at most `R`, the discrete P1
virtual objective is at most `cStar`. The family may be empty. No maximizing price, cutoff
regularity, separately supplied tail budgets, or lower bound on a step size is assumed. -/
theorem discreteP1Objective_le_of_price_constraints (t : Finset ℕ) (r : ℕ → ℝ → ℝ)
    (hr : ∀ i ∈ t, ConcaveOn ℝ (Icc 0 1) (r i))
    (hc : ∀ i ∈ t, ContinuousOn (r i) (Icc 0 1))
    (h0 : ∀ i ∈ t, 0 ≤ r i 0) (h1 : ∀ i ∈ t, 0 ≤ r i 1)
    (hs : ∀ i ∈ t, ∀ p > 1, sellQuantile (r i) p < 1)
    (hC : ∀ p > 1, ∑ i ∈ t, buyerPot (r i) p ≤ R p) :
    discreteP1Objective t r ≤ cStar := by
  apply discreteP1Objective_le_cStar hr hc h0 h1 hs hC
  · obtain ⟨_, hint, hn, hsum⟩ := tail_budgets_two t hr hc h0 h1
      (fun i hi => hs i hi 2 one_lt_two) hC
    exact ⟨fun i => tailBudget (r i) 2, hint, hn, hsum⟩
  · intro ε he _
    obtain ⟨_, hint, hn, hsum⟩ := tail_budgets_uStar t he hr hc h0 h1
      (fun i hi => hs i hi _ (one_lt_Rinv he)) hC
    exact ⟨fun i => tailBudget (r i) (Rinv ε), hint, hn, hsum⟩

end MathlibExt.GameTheory.MechanismDesign.JQDiscreteContinuum
