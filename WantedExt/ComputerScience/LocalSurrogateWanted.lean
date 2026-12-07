/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Batteries.Util.ProofWanted
public import CSLibExt.Algorithms.Lean.MDP.PolicyGradient
public import MathlibExt.InformationTheory.FiniteEntropy
public import MathlibExt.InformationTheory.MeasurePinsker

@[expose] public section

namespace Cslib.Algorithms.Lean.MarkovDecision.Simplex

open MeasureTheory InformationTheory
open MathlibExt.Probability.TotalVariationDistance
open scoped BigOperators ENNReal

/-- The action law of a simplex policy at a state, as a probability mass function. -/
noncomputable def policyPMF {S A : Type*} [Fintype A]
    (π : StochasticPolicy S A) (s : S) : PMF A :=
  PMF.ofFintype (fun a => ENNReal.ofReal (π.prob s a)) (by
    rw [← ENNReal.ofReal_sum_of_nonneg (fun a _ => π.prob_nonneg s a), π.sum_prob s]
    simp)

/-- The maximum over states of the event-supremum total variation distance. -/
noncomputable def maxPolicyTV {S A : Type*} [Fintype S] [Nonempty S] [Fintype A]
    [MeasurableSpace A] [MeasurableSingletonClass A] (π π' : StochasticPolicy S A) : ℝ :=
  Finset.univ.sup' Finset.univ_nonempty fun s =>
    totalVariationDist (policyPMF π s).toMeasure (policyPMF π' s).toMeasure

/-- The maximum over states of the extended-real KL divergence, in the order `π ‖ π'`. -/
noncomputable def maxPolicyKL {S A : Type*} [Fintype S] [Nonempty S] [Fintype A]
    [MeasurableSpace A] [MeasurableSingletonClass A] (π π' : StochasticPolicy S A) : ℝ≥0∞ :=
  Finset.univ.sup' Finset.univ_nonempty fun s =>
    klDiv (policyPMF π s).toMeasure (policyPMF π' s).toMeasure

open Classical in
/-- **Local surrogate of the expected return.** For a finite discounted stochastic MDP with
state reward `r`, initial law `ρ₀` and `0 < γ < 1`, the local surrogate around `π` is
`L π π' = η(π) + ∑ s, ρ_π(s) ∑ a, π'(a | s) A_π(s,a)`.
Here `policyObjective` is the expected discounted return, and the unnormalized visitation
`ρ_π(s)` is the initial-law average of `occupancy π`, divided by `1 - γ`.

The refinements specify the page's divergence conventions: total variation is half the
finite sum of absolute mass differences and the supremum over all events; KL uses the natural
logarithm, zero-mass terms contribute zero, and failure of absolute continuity gives infinity.
`maxPolicyTV` and `maxPolicyKL` give the corresponding maxima over states. Nonempty states and
actions make these maxima and probability laws meaningful; measurable singletons on the finite
action space ensure that every subset is an event. `hr` specializes the MDP's action reward to
the source's state reward.

Source: J. Schulman, S. Levine, P. Moritz, M. I. Jordan and P. Abbeel,
*Trust Region Policy Optimization*, arXiv:1502.05477v5 (2017), Section 2, equations (1)–(4),
Section 3, equation (7) and the maximal KL definition before equation (9).
https://arxiv.org/abs/1502.05477v5 -/
def_wanted localSurrogate {S A : Type*} [Fintype S] [Nonempty S] [DecidableEq S]
    [Fintype A] [Nonempty A] [MeasurableSpace A] [MeasurableSingletonClass A]
    (M : MDP S A ℝ) (hM : M.Stochastic) (r : S → ℝ)
    (hr : ∀ s a, M.reward s a = r s) (ρ₀ : Convexity.StdSimplex ℝ S)
    (γ : ℝ) (hγ0 : 0 < γ) (hγ1 : γ < 1) :
    {L : StochasticPolicy S A → StochasticPolicy S A → ℝ //
      ∀ π π',
        L π π' = policyObjective hM hγ0.le hγ1 (fun s => ρ₀.weights s) π +
          ∑ s, ((∑ s₀, ρ₀.weights s₀ * occupancy hM hγ0.le hγ1 π s₀ s) / (1 - γ)) *
            ∑ a, π'.prob s a * advantage hM hγ0.le hγ1 π s a ∧
        ∀ s,
          totalVariationDist (policyPMF π s).toMeasure (policyPMF π' s).toMeasure =
            (∑ a, |π.prob s a - π'.prob s a|) / 2 ∧
          totalVariationDist (policyPMF π s).toMeasure (policyPMF π' s).toMeasure =
            ⨆ B : Set A, |(policyPMF π s).toMeasure.real B -
              (policyPMF π' s).toMeasure.real B| ∧
          klDiv (policyPMF π s).toMeasure (policyPMF π' s).toMeasure =
            if (policyPMF π s).toMeasure ≪ (policyPMF π' s).toMeasure then
              ENNReal.ofReal (∑ a, π.prob s a * Real.log (π.prob s a / π'.prob s a))
            else ∞}

end Cslib.Algorithms.Lean.MarkovDecision.Simplex
