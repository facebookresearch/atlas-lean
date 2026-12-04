/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import CSLibExt.Algorithms.Lean.MDP.LocalSurrogate
import Mathlib.Analysis.SpecialFunctions.Sigmoid
import Mathlib.Tactic.NormNum

/-!
# Local surrogate of the expected return: tests

A two-state chain with states `false` and `true`, a reward `1` in `true` and `0` in `false` (a
reward of the state alone), and two actions: from `false` the action chooses the next state, and
from `true` every action leads back to `false`. With `γ = 1/2` and the start state `false`, the
policy `stay` (always the action `false`) has return `0`, unnormalized visitation `ρ(false) = 2`,
`ρ(true) = 0` and advantage `1/2` for the action `true` in `false`, so the surrogate of the policy
`go` (always the action `true`) around `stay` is `1`, while the return of `go` is `2/3`: the
surrogate ignores how the visitation changes with the policy, and is exact only at `stay` itself.
The distance checks compare a Dirac vector with the uniform vector on `Bool`: their total variation
distance is `1/2`, their divergence is `log 2` one way and `∞` the other, and two Dirac policies
with different actions in every state are at maximal distance `1` and maximal divergence `∞`.
-/

set_option autoImplicit false

namespace CSLibExtTest.Algorithms.Lean.MDP.LocalSurrogate

open Cslib.Algorithms.Lean.MarkovDecision
open Cslib.Algorithms.Lean.MarkovDecision.Simplex
open Cslib.Algorithms.Lean.MarkovDecision.Simplex.StochasticPolicy
open MeasureTheory InformationTheory Convexity
open Cslib.MachineLearning.GraphicalModels (stdSimplexMeasure)
open MathlibExt.Probability.TotalVariationDistance (totalVariationDist)

/-! ### The two-state chain -/

-- From `false` the action is the next state; from `true` the chain returns to `false`.
private def chain : MDP Bool Bool ℝ where
  reward s _ := if s then 1 else 0
  prob s a s' := if s then (if s' then 0 else 1) else (if s' = a then 1 else 0)

private theorem chain_stochastic : chain.Stochastic := by
  refine ⟨fun s a s' => ?_, fun s a => ?_⟩ <;> cases s <;> cases a <;> try cases s'
  all_goals simp [chain]

private theorem h₀ : (0 : ℝ) ≤ 1 / 2 := by norm_num
private theorem h₁ : (1 / 2 : ℝ) < 1 := by norm_num

-- Start in `false`.
private def start : Bool → ℝ := fun s => if s then 0 else 1

private noncomputable def stay : StochasticPolicy Bool Bool := ofDet fun _ => false
private noncomputable def go : StochasticPolicy Bool Bool := ofDet fun _ => true

private theorem stay_value :
    stochValue chain (1 / 2) chain_stochastic h₀ h₁ stay = fun s => if s then 1 else 0 := by
  symm
  refine eq_stochValue chain_stochastic h₀ h₁ stay fun s => ?_
  cases s <;> norm_num [stay, ofDet_prob, Fintype.sum_bool, qValue, chain]

private theorem go_value :
    stochValue chain (1 / 2) chain_stochastic h₀ h₁ go = fun s => if s then 4 / 3 else 2 / 3 := by
  symm
  refine eq_stochValue chain_stochastic h₀ h₁ go fun s => ?_
  cases s <;> norm_num [go, ofDet_prob, Fintype.sum_bool, qValue, chain]

private theorem stay_advantage (s a : Bool) :
    advantage chain_stochastic h₀ h₁ stay s a = if s = false ∧ a = true then 1 / 2 else 0 := by
  unfold advantage stochQValue
  rw [stay_value]
  cases s <;> cases a <;> norm_num [qValue, chain, Fintype.sum_bool]

-- In the chain of `stay`, `false` is absorbing and `true` leads to `false`.
private theorem stay_kernel (s s' : Bool) :
    policyKernel chain stay s s' = if s' then 0 else 1 := by
  cases s <;> cases s' <;> norm_num [policyKernel, stay, ofDet_prob, Fintype.sum_bool, chain]

private theorem stay_visitation (s : Bool) :
    visitationFrequency chain_stochastic h₀ h₁ start stay s = if s then 0 else 2 := by
  -- The value of the indicator reward of `s` in the chain of `stay`.
  have hV : mrpValue (policyKernel chain stay) (policyKernel_mem chain_stochastic stay) h₀ h₁
      (Pi.single s 1) = fun s' => if s then (if s' then 1 else 0) else (if s' then 1 else 2) := by
    symm
    refine eq_mrpValue _ h₀ h₁ fun s' => ?_
    cases s <;> cases s' <;> norm_num [Fintype.sum_bool, stay_kernel]
  simp only [visitationFrequency, occupancy, visitation, hV, Fintype.sum_bool, start]
  cases s <;> norm_num

-- `L_stay(go) = 1`.
private theorem surrogate_stay_go :
    localSurrogate chain_stochastic h₀ h₁ start stay go = 1 := by
  simp only [localSurrogate, policyObjective, stay_value, stay_visitation, stay_advantage,
    Fintype.sum_bool, start, go, ofDet_prob]
  norm_num

-- `η(go) = 2/3`.
private theorem return_go : policyObjective chain_stochastic h₀ h₁ start go = 2 / 3 := by
  simp only [policyObjective, go_value, Fintype.sum_bool, start]
  norm_num

-- The surrogate is not the return away from the policy it is built around.
example : localSurrogate chain_stochastic h₀ h₁ start stay go ≠
    policyObjective chain_stochastic h₀ h₁ start go := by
  rw [surrogate_stay_go, return_go]
  norm_num

-- It is exact at that policy, where the return of `stay` is `0`.
example : localSurrogate chain_stochastic h₀ h₁ start stay stay = 0 := by
  rw [localSurrogate_self]
  simp only [policyObjective, stay_value, Fintype.sum_bool, start]
  norm_num

-- The return of `go` as a discounted series of expected rewards.
example : HasSum (fun t => (1 / 2 : ℝ) ^ t *
      ∑ s, (∑ s₀, start s₀ * (policyKernel chain go ^ t) s₀ s) * (if s then 1 else 0))
    (2 / 3) := by
  rw [← return_go]
  exact hasSum_policyObjective chain_stochastic h₀ h₁ (fun _ _ => rfl) start go

-- The performance difference lemma with the visitation frequency, for `go` against `stay`.
example : policyObjective chain_stochastic h₀ h₁ start go =
    policyObjective chain_stochastic h₀ h₁ start stay +
      ∑ s, visitationFrequency chain_stochastic h₀ h₁ start go s *
        ∑ a, go.prob s a * advantage chain_stochastic h₀ h₁ stay s a :=
  policyObjective_eq_add_sum_visitationFrequency chain_stochastic h₀ h₁ start stay go

/-! ### First-order agreement along a mixture -/

-- The mixture `(1 - σ(t)) stay + σ(t) go`, with the logistic function `σ`.
private noncomputable def mixed (t : ℝ) : StochasticPolicy Bool Bool :=
  mix (Real.sigmoid t) (Real.sigmoid_nonneg t) (Real.sigmoid_le_one t) stay go

private theorem mixed_prob (t : ℝ) (s a : Bool) :
    (mixed t).prob s a = if a then Real.sigmoid t else 1 - Real.sigmoid t := by
  cases a <;> simp [mixed, mix_prob, stay, go, ofDet_prob]

private theorem mixed_deriv (s a : Bool) :
    HasFDerivAt (fun t => (mixed t).prob s a)
      (ContinuousLinearMap.toSpanSingleton ℝ (if a then 1 / 4 else -(1 / 4))) 0 := by
  have h := Real.hasDerivAt_sigmoid 0
  cases a
  · convert (HasDerivAt.const_sub 1 h).hasFDerivAt using 1 <;>
      norm_num [mixed_prob, Real.sigmoid_zero]
  · convert h.hasFDerivAt using 1 <;> norm_num [mixed_prob, Real.sigmoid_zero]

example : HasFDerivAt (fun t => localSurrogate chain_stochastic h₀ h₁ start (mixed 0) (mixed t))
    (fderiv ℝ (fun t => policyObjective chain_stochastic h₀ h₁ start (mixed t)) 0) 0 :=
  (hasFDerivAt_localSurrogate chain_stochastic h₀ h₁ start mixed_deriv).2

/-! ### Distances between action distributions -/

-- The uniform vector on `Bool`.
private noncomputable def half : StdSimplex ℝ Bool :=
  StdSimplex.duple true false (s := (1 / 2 : ℝ)) (t := 1 / 2) (by norm_num) (by norm_num)
    (by norm_num)

private theorem half_weights (a : Bool) : half.weights a = 1 / 2 := by
  cases a <;> simp [half, StdSimplex.duple]

private theorem single_weights (a b : Bool) :
    (StdSimplex.single (R := ℝ) b).weights a = if a = b then 1 else 0 := by
  simp [StdSimplex.single, Finsupp.single_apply, eq_comm]

-- The total variation distance of `δ_true` and the uniform vector is `1/2`, as a supremum over
-- events.
example : totalVariationDist (stdSimplexMeasure (StdSimplex.single (R := ℝ) true))
    (stdSimplexMeasure half) = 1 / 2 := by
  rw [← tvDist_eq_totalVariationDist, MathlibExt.Probability.MarkovMixing.tvDist]
  simp only [single_weights, half_weights, Fintype.sum_bool]
  norm_num

-- `KL(δ_true ‖ uniform) = log 2`.
example : klDiv (stdSimplexMeasure (StdSimplex.single (R := ℝ) true)) (stdSimplexMeasure half) =
    ENNReal.ofReal (Real.log 2) := by
  rw [klDiv_stdSimplexMeasure]
  split_ifs with h
  · simp only [single_weights, half_weights, Fintype.sum_bool]
    norm_num
  · exact absurd (fun a ha => by norm_num [half_weights] at ha) h

-- `KL(uniform ‖ δ_true) = ∞`: the uniform vector charges `false`, which `δ_true` does not.
example : klDiv (stdSimplexMeasure half) (stdSimplexMeasure (StdSimplex.single (R := ℝ) true)) =
    ⊤ := by
  rw [klDiv_stdSimplexMeasure]
  split_ifs with h
  · have := h false (by simp)
    norm_num [half_weights] at this
  · rfl

-- Two Dirac policies with different actions in every state are at maximal distance `1`.
example : maxTVDist (ofDet (id : Bool → Bool)) (ofDet not) = 1 := by
  have h : ∀ s : Bool, MathlibExt.Probability.MarkovMixing.tvDist ((ofDet id).prob s)
      ((ofDet not).prob s) = 1 := fun s => by
    cases s <;> norm_num [MathlibExt.Probability.MarkovMixing.tvDist, ofDet_prob, Fintype.sum_bool]
  simp only [maxTVDist, h, ciSup_const]

-- Their maximal divergence is infinite.
example : maxKLDiv (ofDet (id : Bool → Bool)) (ofDet not) = ⊤ := by
  refine top_le_iff.1 ((top_le_iff.2 ?_).trans (klDiv_le_maxKLDiv _ _ true))
  rw [klDiv_stdSimplexMeasure]
  split_ifs with h
  · have := h true (by simp [ofDet])
    simp [ofDet] at this
  · rfl

#print axioms hasSum_visitationFrequency
#print axioms hasSum_policyObjective
#print axioms localSurrogate_self
#print axioms hasFDerivAt_localSurrogate
#print axioms tvDist_eq_totalVariationDist
#print axioms klDiv_stdSimplexMeasure

end CSLibExtTest.Algorithms.Lean.MDP.LocalSurrogate
