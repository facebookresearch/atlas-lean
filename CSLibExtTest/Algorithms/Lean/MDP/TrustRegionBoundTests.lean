/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import CSLibExt.Algorithms.Lean.MDP.TrustRegionBound
import Mathlib.Tactic.NormNum

/-!
# Trust-region policy improvement bound: tests

The two-state chain of the local surrogate tests: states `false` and `true`, a reward `1` in
`true` and `0` in `false`, and two actions; from `false` the action chooses the next state, and
from `true` every action leads back to `false`. With `γ = 1/2`, the start state `false`, the policy
`stay` (always the action `false`) and the policy `go` (always the action `true`):

- the three parts of the bound apply to `stay` and `go`, and to every sequence of policies;
- the maximal total variation distance between `stay` and `go` is `1`, as their action
  distributions are point masses at different actions in both states;
- the maximal divergence of `go` from `stay` is `∞`, so the Kullback–Leibler form of the bound
  around `stay` is trivial at `go`;
- the penalized surrogate of a policy around itself is its return.
-/

@[expose] public section

set_option autoImplicit false

namespace CSLibExtTest.Algorithms.Lean.MDP.TrustRegionBoundTests

open Cslib.Algorithms.Lean.MarkovDecision
open Cslib.Algorithms.Lean.MarkovDecision.Simplex
open Cslib.Algorithms.Lean.MarkovDecision.Simplex.StochasticPolicy
open MeasureTheory InformationTheory
open Cslib.MachineLearning.GraphicalModels (stdSimplexMeasure)

/-- A two-state chain: from `false` the action is the next state, from `true` the chain returns to
`false`, and the reward is $1$ in `true` and $0$ in `false`. -/
def chain : MDP Bool Bool ℝ where
  reward s _ := if s then 1 else 0
  prob s a s' := if s then (if s' then 0 else 1) else (if s' = a then 1 else 0)

theorem chain_stochastic : chain.Stochastic := by
  refine ⟨fun s a s' => ?_, fun s a => ?_⟩ <;> cases s <;> cases a <;> try cases s'
  all_goals simp [chain]

theorem h₀ : (0 : ℝ) ≤ 1 / 2 := by norm_num
theorem h₁ : (1 / 2 : ℝ) < 1 := by norm_num

/-- The initial distribution, the point mass at `false`. -/
def start : Bool → ℝ := fun s => if s then 0 else 1

theorem start_nonneg (s : Bool) : 0 ≤ start s := by
  cases s <;> simp [start]

theorem sum_start : ∑ s, start s = 1 := by
  simp [start]

/-- The policy that always takes the action `false`. -/
noncomputable def stay : StochasticPolicy Bool Bool := ofDet fun _ => false

/-- The policy that always takes the action `true`. -/
noncomputable def go : StochasticPolicy Bool Bool := ofDet fun _ => true

/-- The total variation form of the bound applies to `stay` and `go`. -/
example : localSurrogate chain_stochastic h₀ h₁ start stay go -
      4 * (⨆ s, ⨆ a, |advantage chain_stochastic h₀ h₁ stay s a|) * (1 / 2) / (1 - 1 / 2) ^ 2 *
        maxTVDist stay go ^ 2 ≤
    policyObjective chain_stochastic h₀ h₁ start go :=
  (policyObjective_ge_localSurrogate_sub chain_stochastic h₀ h₁ start_nonneg sum_start).1 stay go

/-- The maximal total variation distance between `stay` and `go` is $1$. -/
example : maxTVDist stay go = 1 := by
  have h : ∀ s, MathlibExt.Probability.MarkovMixing.tvDist (stay.prob s) (go.prob s) = 1 :=
    fun s => by
      simp [MathlibExt.Probability.MarkovMixing.tvDist, stay, go, ofDet_prob]
      norm_num
  simp only [maxTVDist, h, ciSup_const]

/-- The maximal divergence of `go` from `stay` is infinite: the action distributions are point
masses at different actions. -/
example : maxKLDiv stay go = ⊤ := by
  refine eq_top_iff.2 ((le_of_eq ?_).trans (klDiv_le_maxKLDiv stay go false))
  have hgo : go.prob false false = 0 := by simp [go, ofDet_prob]
  have hstay : stay.prob false false = 1 := by simp [stay, ofDet_prob]
  have hnot : ¬ ∀ a, (go false).weights a = 0 → (stay false).weights a = 0 := fun h => by
    have := h false hgo
    change stay.prob false false = 0 at this
    rw [hstay] at this
    exact one_ne_zero this
  rw [klDiv_stdSimplexMeasure]
  simp only [hnot, ↓reduceIte]

/-- The Kullback–Leibler form of the bound applies to `stay` and `go`. -/
example : ((localSurrogate chain_stochastic h₀ h₁ start stay go : ℝ) : EReal) -
      ((4 * (⨆ s, ⨆ a, |advantage chain_stochastic h₀ h₁ stay s a|) * (1 / 2) /
          (1 - 1 / 2) ^ 2 : ℝ) : EReal) * ((maxKLDiv stay go : ENNReal) : EReal) ≤
    ((policyObjective chain_stochastic h₀ h₁ start go : ℝ) : EReal) :=
  (policyObjective_ge_localSurrogate_sub chain_stochastic h₀ h₁ start_nonneg sum_start).2.1
    stay go

/-- The penalized surrogate of a policy around itself is its return. -/
example (π : StochasticPolicy Bool Bool) :
    penalizedSurrogate chain_stochastic h₀ h₁ start π π =
      ((policyObjective chain_stochastic h₀ h₁ start π : ℝ) : EReal) := by
  simp [penalizedSurrogate, maxKLDiv, klDiv_self, localSurrogate_self]

/-- A sequence of policies each maximizing the penalized surrogate around the previous one has
nondecreasing returns. -/
example (π : ℕ → StochasticPolicy Bool Bool)
    (hmax : ∀ i π', penalizedSurrogate chain_stochastic h₀ h₁ start (π i) π' ≤
      penalizedSurrogate chain_stochastic h₀ h₁ start (π i) (π (i + 1))) :
    Monotone fun i => policyObjective chain_stochastic h₀ h₁ start (π i) :=
  ((policyObjective_ge_localSurrogate_sub chain_stochastic h₀ h₁ start_nonneg sum_start).2.2
    π).2 hmax

end CSLibExtTest.Algorithms.Lean.MDP.TrustRegionBoundTests
