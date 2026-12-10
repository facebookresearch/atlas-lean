/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Algorithms.Lean.MDP.VTrace

/-!
# V-trace tests

One state, two actions, the uniform behaviour policy `μ`, and a segment of one step that takes
the first action with reward `1`:

* On-policy, with `ρ̄ = c̄ = 1` and `γ = 1/2`, the target is the one-step Bellman target
  `r_s + γ V(x_{s+1})`, here `2` for `V = 2`.
* For the target policy that always takes the first action, the ratio is `2`; with `ρ̄ = 3/2` the
  weight `ρ_s` is truncated to `3/2`, and the target of `V = 0` is `3/2`.
* With `ρ̄ = c̄ = 0` every weight vanishes and the target is `V(x_s)`.
* A two-step segment with `c̄ = 1/2 < ρ̄ = 3/2`: the trace weight `c_s` is truncated to `1/2`, and
  the target of `V = 0` is `15/8`.
* With `π = μ` and `ρ̄ = 1`, the policy V-trace evaluates is `μ`, at the state and as a stochastic
  policy; with `ρ̄ = 0`, its support condition `∑_b min(ρ̄ μ(b | x), π(b | x)) > 0` fails.
* For the target policy that always takes the first action and `ρ̄ = 1`, the policy V-trace
  evaluates is that target policy.
* For the behaviour policy that always takes the first action, so `μ(b | x) = 0` for the second
  action `b`, and the uniform target policy, with `ρ̄ = 1`, the policy V-trace evaluates puts all
  its mass on the first action.
-/

@[expose] public section

namespace Cslib.Algorithms.Lean.MarkovDecision.VTraceTests

open Convexity Finset
open Cslib.Algorithms.Lean.MarkovDecision.Simplex (StochasticPolicy)
open Cslib.Algorithms.Lean.MarkovDecision.VTrace

/-- The uniform probability vector on two actions. -/
noncomputable def unif : StdSimplex ℝ (Fin 2) where
  weights := Finsupp.equivFunOnFinite.symm ![1 / 2, 1 / 2]
  nonneg a := by fin_cases a <;> norm_num
  total := by
    rw [Finsupp.sum_fintype _ _ (by simp)]
    norm_num [Fin.sum_univ_two]

/-- The uniform behaviour policy on one state. -/
noncomputable def μ₀ : StochasticPolicy Unit (Fin 2) := fun _ => unif

/-- The target policy that always takes the first action. -/
noncomputable def π₀ : StochasticPolicy Unit (Fin 2) := StochasticPolicy.ofDet fun _ => 0

lemma μ₀_prob (x : Unit) (a : Fin 2) : μ₀.prob x a = 1 / 2 := by
  fin_cases a <;> simp [μ₀, unif, StochasticPolicy.prob]

lemma π₀_prob (x : Unit) (a : Fin 2) : π₀.prob x a = if a = 0 then 1 else 0 := by
  simp [π₀, StochasticPolicy.ofDet_prob]

/-- A segment of one step from time `0`, taking the first action with reward `1`. -/
noncomputable def seg : Segment μ₀ where
  start := 0
  length := 1
  one_le_length := le_rfl
  state _ := ()
  action _ := 0
  reward _ := 1
  prob_pos _ _ _ := by rw [μ₀_prob]; norm_num

/-- A segment of two steps from time `0`, taking the first action with reward `1` at each step. -/
noncomputable def seg₂ : Segment μ₀ where
  start := 0
  length := 2
  one_le_length := by norm_num
  state _ := ()
  action _ := 0
  reward _ := 1
  prob_pos _ _ _ := by rw [μ₀_prob]; norm_num

/-- `γ = 1/2`, `ρ̄ = c̄ = 1`. -/
noncomputable def P₁ : Parameters where
  discount := 1 / 2
  rhoBar := 1
  cBar := 1
  discount_nonneg := by norm_num
  discount_lt_one := by norm_num
  cBar_nonneg := by norm_num
  cBar_le_rhoBar := le_rfl

/-- `γ = 1/2`, `ρ̄ = 3/2`, `c̄ = 1`. -/
noncomputable def P₂ : Parameters where
  discount := 1 / 2
  rhoBar := 3 / 2
  cBar := 1
  discount_nonneg := by norm_num
  discount_lt_one := by norm_num
  cBar_nonneg := by norm_num
  cBar_le_rhoBar := by norm_num

/-- `γ = 1/2`, `ρ̄ = c̄ = 0`. -/
noncomputable def P₀ : Parameters where
  discount := 1 / 2
  rhoBar := 0
  cBar := 0
  discount_nonneg := by norm_num
  discount_lt_one := by norm_num
  cBar_nonneg := le_rfl
  cBar_le_rhoBar := le_rfl

/-- `γ = 1/2`, `ρ̄ = 3/2`, `c̄ = 1/2`. -/
noncomputable def P₃ : Parameters where
  discount := 1 / 2
  rhoBar := 3 / 2
  cBar := 1 / 2
  discount_nonneg := by norm_num
  discount_lt_one := by norm_num
  cBar_nonneg := by norm_num
  cBar_le_rhoBar := by norm_num

/-- On-policy, the one-step target is `r_s + γ V(x_{s+1})`. -/
theorem nStepTarget_onPolicy : nStepTarget P₁ μ₀ μ₀ (fun _ => 2) seg = 2 := by
  obtain ⟨-, h₁, h₂⟩ := nStepTarget_self P₁ le_rfl μ₀ (fun _ => 2) seg
  rw [h₁, h₂]
  norm_num [seg, P₁]

/-- The weight `ρ_s = min(ρ̄, 2)` is truncated to `ρ̄ = 3/2`. -/
theorem nStepTarget_truncated : nStepTarget P₂ π₀ μ₀ (fun _ => 0) seg = 3 / 2 := by
  simp only [nStepTarget, truncatedRatio, π₀_prob, μ₀_prob, seg, P₂]
  norm_num

/-- With `ρ̄ = c̄ = 0`, the target is `V(x_s)`. -/
theorem nStepTarget_zero_levels (V : Unit → ℝ) : nStepTarget P₀ π₀ μ₀ V seg = V () := by
  simp only [nStepTarget, truncatedRatio, π₀_prob, μ₀_prob, seg, P₀]
  norm_num

/-- Two steps: the term of `t = s` is `ρ_s = 3/2`, and that of `t = s + 1` is
`γ c_s ρ_{s+1} = (1/2)(1/2)(3/2)`, with `c_s` truncated at `c̄ = 1/2`; the target of `V = 0` is
`3/2 + 3/8`. -/
theorem nStepTarget_two_steps : nStepTarget P₃ π₀ μ₀ (fun _ => 0) seg₂ = 15 / 8 := by
  simp only [nStepTarget, truncatedRatio, π₀_prob, μ₀_prob, seg₂, P₃]
  simp [Finset.sum_range_succ]
  norm_num

lemma sum_min_self_pos : 0 < ∑ b, min (1 * μ₀.prob () b) (μ₀.prob () b) := by
  simp only [μ₀_prob, Fin.sum_univ_two]
  norm_num

/-- With `π = μ` and `ρ̄ = 1`, the policy V-trace evaluates is `μ`. -/
theorem evaluatedPolicy_self (a : Fin 2) :
    (evaluatedPolicy 1 zero_le_one μ₀ μ₀ () sum_min_self_pos).weights a = μ₀.prob () a := by
  rw [evaluatedPolicy_weights]
  simp only [μ₀_prob, Fin.sum_univ_two]
  norm_num

/-- With `π = μ` and `ρ̄ = 1`, the stochastic policy V-trace evaluates is `μ` at every state. -/
theorem evaluatedStochasticPolicy_self (x : Unit) (a : Fin 2) :
    (evaluatedStochasticPolicy 1 zero_le_one μ₀ μ₀ fun _ => sum_min_self_pos).prob x a =
      μ₀.prob x a := by
  exact evaluatedPolicy_self a

/-- With `ρ̄ = 0`, the support condition of the policy V-trace evaluates fails. -/
theorem not_support_zero : ¬ 0 < ∑ b, min (0 * μ₀.prob () b) (π₀.prob () b) := by
  simp only [μ₀_prob, π₀_prob, Fin.sum_univ_two]
  norm_num

lemma sum_min_π₀_pos : 0 < ∑ b, min (1 * μ₀.prob () b) (π₀.prob () b) := by
  simp only [μ₀_prob, π₀_prob, Fin.sum_univ_two]
  norm_num

/-- For the target policy that always takes the first action and `ρ̄ = 1`, the policy V-trace
evaluates is that target policy. -/
theorem evaluatedPolicy_π₀ (a : Fin 2) :
    (evaluatedPolicy 1 zero_le_one π₀ μ₀ () sum_min_π₀_pos).weights a = π₀.prob () a := by
  rw [evaluatedPolicy_weights]
  fin_cases a <;> norm_num [μ₀_prob, π₀_prob, Fin.sum_univ_two]

lemma sum_min_μπ_pos : 0 < ∑ b, min (1 * π₀.prob () b) (μ₀.prob () b) := by
  simp only [μ₀_prob, π₀_prob, Fin.sum_univ_two]
  norm_num

/-- With the behaviour policy `π₀`, which gives the second action probability `0`, and the uniform
target policy `μ₀`, the policy V-trace evaluates with `ρ̄ = 1` puts all its mass on the first
action. -/
theorem evaluatedPolicy_behaviour_zero (a : Fin 2) :
    (evaluatedPolicy 1 zero_le_one μ₀ π₀ () sum_min_μπ_pos).weights a = if a = 0 then 1 else 0 := by
  rw [evaluatedPolicy_weights]
  fin_cases a <;> norm_num [μ₀_prob, π₀_prob, Fin.sum_univ_two]

end Cslib.Algorithms.Lean.MarkovDecision.VTraceTests
