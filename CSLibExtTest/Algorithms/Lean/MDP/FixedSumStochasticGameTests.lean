/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import CSLibExt.Algorithms.Lean.MDP.FixedSumStochasticGame
import MathlibExt.Probability.ProbabilityMassFunction.Uniform
import Mathlib.Tactic.NormNum

/-! # Tests for fixed-sum stochastic games -/

namespace Cslib.Algorithms.Lean.MarkovDecision

open FixedSumStochasticGame

/-! ### Matching pennies as a one-state game -/

-- The agent wins `1` when the two coins match, the adversary when they differ.
private noncomputable def pennies : FixedSumStochasticGame Unit Bool Bool where
  reward _ ab := if ab.1 = ab.2 then 1 else 0
  prob _ _ _ := 1
  adversaryReward _ ab := if ab.1 = ab.2 then 0 else 1
  stochastic := ⟨fun _ _ _ => zero_le_one, fun _ _ => by simp⟩
  fixedSum _ := ⟨1, fun ab => by split_ifs <;> norm_num⟩
  rmax := 1
  reward_mem _ ab := by split_ifs <;> norm_num
  adversaryReward_mem _ ab := by split_ifs <;> norm_num

private noncomputable def heads (X : Type) (x : X) : Policy Unit Bool Bool X :=
  fun _ _ => PMF.pure x

-- A history records the payoffs of each joint action.
example : pennies.withPayoffs 1 ((), (true, false), ()) = ((), ((true, false), (0, 1)), ()) := by
  simp [withPayoffs, pennies, History.last]

-- The stage game in strategic form pays the two players a constant sum.
example (σ : ∀ p, stageActions Bool Bool p) :
    (pennies.stageGame ()).payoff false σ + (pennies.stageGame ()).payoff true σ = 1 := by
  simp only [stageGame, pennies, cond]
  split_ifs <;> norm_num

private theorem pennies_law_one (π : Policy Unit Bool Bool Bool) (ρ : Policy Unit Bool Bool Bool)
    (a b : Bool) :
    (HistoryPolicy.law pennies.toMDP pennies.stochastic (pennies.jointPolicy π ρ) () 1
      ((), (a, b), ())).toReal = (π 0 () a).toReal * (ρ 0 () b).toReal := by
  rw [HistoryPolicy.law_toReal_apply_succ _ _ _ () 0 () (a, b) (),
    pennies.jointPolicy_actionLaw_apply, HistoryPolicy.law_toReal_apply]
  simp [HistoryPolicy.weight, HistoryPolicy.factors, History.origin, withPayoffs, pennies,
    ENNReal.toReal_mul]

-- The one-step value is the expected payoff of the first joint action.
private theorem pennies_averageValue_one (π : Policy Unit Bool Bool Bool)
    (ρ : Policy Unit Bool Bool Bool) :
    pennies.averageValue () π ρ 1 =
      ∑ a : Bool, ∑ b : Bool, (π 0 () a).toReal * (ρ 0 () b).toReal * (if a = b then 1 else 0) := by
  rw [averageValue_eq_sum_expectedReward]
  simp only [PNat.one_coe, Finset.range_one, Finset.sum_singleton, Nat.cast_one, div_one]
  unfold HistoryPolicy.expectedReward
  rw [Fintype.sum_prod_type, Fintype.sum_unique, Fintype.sum_prod_type, Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => ?_
  rw [Fintype.sum_unique]
  exact congrArg₂ (· * ·) (pennies_law_one π ρ a b) rfl

-- When both coins show heads the agent wins; against tails it loses.
example : pennies.averageValue () (heads Bool true) (heads Bool true) 1 = 1 := by
  rw [pennies_averageValue_one]
  simp [heads]

example : pennies.averageValue () (heads Bool true) (heads Bool false) 1 = 0 := by
  rw [pennies_averageValue_one]
  simp [heads]

-- A fair coin earns `1 / 2` against every one-step adversary.
example (ρ : Policy Unit Bool Bool Bool) :
    pennies.averageValue () (fun _ _ => PMF.uniformFintype Bool) ρ 1 = 1 / 2 := by
  rw [pennies_averageValue_one]
  have hρ : (ρ 0 () false).toReal + (ρ 0 () true).toReal = 1 := by
    have := (isRowStochastic_ofPMF fun _ : Unit => ρ 0 ()).2 ()
    simpa [ofPMF, Fintype.sum_bool, add_comm] using this
  norm_num [Fintype.sum_bool, PMF.uniformFintype_apply]
  linarith

-- The infimum over adversaries finds the losing response: the guaranteed value of always
-- playing heads is `0`, attained by a deterministic adversary.
example : pennies.guaranteedValue () (heads Bool true) 1 = 0 := by
  refine le_antisymm ?_ (pennies.guaranteedValue_nonneg _ _ _)
  calc pennies.guaranteedValue () (heads Bool true) 1
      ≤ pennies.averageValue () (heads Bool true) (heads Bool false) 1 :=
        pennies.guaranteedValue_le_averageValue _ _ _ _
    _ = 0 := by
        rw [pennies_averageValue_one]
        simp [heads]

example : ∃ ρ : Policy Unit Bool Bool Bool, (∀ t h, ∃ b, ρ t h = PMF.pure b) ∧
    pennies.guaranteedValue () (heads Bool true) 1 = pennies.averageValue () (heads Bool true) ρ 1 :=
  let ⟨ρ, hdet, heq, _⟩ := pennies.exists_deterministic_minimizer () (heads Bool true) 1
  ⟨ρ, hdet, heq⟩

/-! ### A game with a constant payoff -/

-- The agent always receives `1 / 2`, so every policy has value `1 / 2` and mixes at once.
private noncomputable def flat : FixedSumStochasticGame Unit Bool Bool where
  reward _ _ := 1 / 2
  prob _ _ _ := 1
  adversaryReward _ _ := 1 / 2
  stochastic := ⟨fun _ _ _ => zero_le_one, fun _ _ => by simp⟩
  fixedSum _ := ⟨1, fun _ => by norm_num⟩
  rmax := 1
  reward_mem _ _ := by norm_num
  adversaryReward_mem _ _ := by norm_num

private theorem flat_totalReward : ∀ (t : ℕ) (h : MarkovDecision.History Unit (Bool × Bool) t),
    flat.totalReward t h = t / 2
  | 0, _ => by simp [totalReward]
  | t + 1, h => by
    rw [totalReward, flat_totalReward t h.1]
    simp only [flat]
    push_cast
    ring

private theorem flat_averageValue (s : Unit) (π : Policy Unit Bool Bool Bool)
    (ρ : Policy Unit Bool Bool Bool) (T : ℕ+) : flat.averageValue s π ρ T = 1 / 2 := by
  have hT : ((T : ℕ) : ℝ) ≠ 0 := by exact_mod_cast T.ne_zero
  have hc (h : MarkovDecision.History Unit (Bool × Bool) T) :
      flat.totalReward T h / ((T : ℕ) : ℝ) = 1 / 2 := by
    rw [flat_totalReward]
    field_simp
  simp only [averageValue, hc]
  rw [← Finset.sum_mul, flat.sum_law_toReal, one_mul]

private theorem flat_value (π : Policy Unit Bool Bool Bool) : flat.value π = 1 / 2 := by
  have : Nonempty (Policy Unit Bool Bool Bool) := ⟨heads Bool true⟩
  simp only [value, longRunValue, guaranteedValue, flat_averageValue, ciInf_const,
    Filter.liminf_const]

example (π : Policy Unit Bool Bool Bool) {ε : ℝ} (hε : 0 < ε) :
    flat.returnMixingTime hε π = 1 := by
  refine le_antisymm (flat.returnMixingTime_le hε fun s ρ t _ => ?_) one_le
  rw [flat_value, flat_averageValue]
  linarith

/-! ### Markov decision processes -/

private noncomputable def toy : MDP Unit Bool ℝ where
  reward _ a := if a then 1 else 0
  prob _ _ _ := 1

private theorem toy_stochastic : toy.Stochastic :=
  ⟨fun _ _ _ => by simp [toy], fun _ _ => by simp [toy]⟩

private theorem toy_reward_mem (s : Unit) (a : Bool) : toy.reward s a ∈ Set.Icc 0 1 := by
  cases a <;> simp [toy]

-- The game of an MDP has the MDP as its agent's MDP.
example : (ofMDP toy toy_stochastic 1 toy_reward_mem).agentMDP = toy := rfl

-- Its adversary's payoff is the bound minus the agent's payoff.
example (a : Bool) :
    (ofMDP toy toy_stochastic 1 toy_reward_mem).adversaryReward () (a, ()) = 1 - toy.reward () a :=
  rfl

-- Every history-dependent policy of the MDP comes from an agent policy with the same values.
example (σ : HistoryPolicy (fun _ : Unit => (Set.univ : Set Bool))) (T : ℕ+) :
    ∃ π : Policy Unit Bool Unit Bool,
      (ofMDP toy toy_stochastic 1 toy_reward_mem).guaranteedValue () π T =
        (∑ t ∈ Finset.range T, HistoryPolicy.expectedReward toy toy_stochastic σ () t) / (T : ℕ) :=
  let ⟨_, π, _, hπ⟩ := exists_policy_ofMDP toy toy_stochastic 1 toy_reward_mem σ
  ⟨π, (hπ () T).2⟩

-- With a single adversary action, all adversary policies give the guaranteed value.
example (π : Policy Unit Bool Unit Bool) (ρ ρ' : Policy Unit Bool Unit Unit) (T : ℕ+) :
    (ofMDP toy toy_stochastic 1 toy_reward_mem).averageValue () π ρ T =
      (ofMDP toy toy_stochastic 1 toy_reward_mem).averageValue () π ρ' T := by
  obtain ⟨h, -⟩ := (ofMDP toy toy_stochastic 1 toy_reward_mem).guaranteedValue_eq_agentMDP () π T
  rw [h ρ, h ρ']

end Cslib.Algorithms.Lean.MarkovDecision
