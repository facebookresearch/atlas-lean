/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.MachineLearning.HedgeGameDynamics
import MathlibExt.GameTheory.RegretInducedLoss
import Mathlib.Data.Fin.Tuple.Basic
import Mathlib.Tactic.NormNum

/-!
# Hedge dynamics tests

The fixtures check normalization of unit weights, invariance under zero costs, the effect of
signed costs with a single action, and two rounds of genuinely coupled play. Only public
computation lemmas are used to observe the run.
-/

namespace Cslib.MachineLearning.Hedge

open Convexity Finset Real
open MathlibExt.GameTheory.CorrelatedEquilibrium (pureCost)
open MathlibExt.GameTheory.Regret (pureCost_eq_sum_filter)

private def unitRate {ι : Type*} (_ : ι) : Set.Ioi (0 : ℝ) := ⟨1, by norm_num⟩

private def zeroCost {ι : Type*} {n : ι → ℕ} (_ : ι) (_ : ∀ i, Fin (n i)) :
    Set.Icc (-1 : ℝ) 1 := ⟨0, by norm_num [Set.mem_Icc]⟩

private noncomputable abbrev zeroRun :=
  gameDynamics (ι := Fin 2) (n := fun _ => 2) (fun _ => by decide) zeroCost unitRate

-- Each player starts at 1/2 on each of its two actions, since the initial total is 2.
example (i a : Fin 2) : (zeroRun 0 i).2.weights a = 1 / 2 := by
  rw [gameDynamics_probability]
  norm_num [gameDynamics_weight_zero, Fin.sum_univ_two]

-- With no losses, both weights are still one at every round.
private theorem zeroRun_weight (t : ℕ) (i a : Fin 2) : (zeroRun t i).1.val a = 1 := by
  induction t with
  | zero => rw [gameDynamics_weight_zero]
  | succ t ih =>
    rw [gameDynamics_weight_succ, ih, pureCost_eq_sum_filter]
    simp [zeroCost]

example (t : ℕ) (i a : Fin 2) : (zeroRun t i).2.weights a = 1 / 2 := by
  rw [gameDynamics_probability]
  norm_num [zeroRun_weight, Fin.sum_univ_two]

private def negativeCost (_ : Fin 1) (_ : Fin 1 → Fin 1) : Set.Icc (-1 : ℝ) 1 :=
  ⟨-1, by norm_num [Set.mem_Icc]⟩

private noncomputable abbrev singletonRun :=
  gameDynamics (n := fun _ : Fin 1 => 1) (fun _ => by decide) negativeCost unitRate

-- In a one-player, one-action game the product over opponents is empty, so the signed cost
-- is -1 and the first update multiplies the weight by exp 1.
example : (singletonRun 1 0).1.val 0 = exp 1 := by
  rw [gameDynamics_weight_succ, gameDynamics_weight_zero, pureCost_eq_sum_filter, sum_filter,
    ← singleton_eq_univ (fun _ : Fin 1 => (0 : Fin 1)), sum_singleton]
  simp [negativeCost, unitRate]

example (t : ℕ) : (singletonRun t 0).2.weights 0 = 1 := by
  simpa only [Fin.sum_univ_one] using StdSimplex.total_of_fintype (singletonRun t 0).2

-- With no players the trace is defined, but each round has no coordinates.
example (t : ℕ) :
    gameDynamics (n := fun _ : Fin 0 => 0) (fun i => i.elim0) zeroCost unitRate t =
      fun i => i.elim0 := by
  funext i
  exact i.elim0

-- Both players pay 1 only at (1,1), and their rates are 2 and 1 respectively.
private noncomputable def coupledCost (_ : Fin 2) (s : Fin 2 → Fin 2) : Set.Icc (-1 : ℝ) 1 :=
  ⟨if s 0 = 1 ∧ s 1 = 1 then 1 else 0, by
    split_ifs <;> norm_num [Set.mem_Icc]⟩

private noncomputable def coupledRate (i : Fin 2) : Set.Ioi (0 : ℝ) :=
  ⟨if i = 0 then 2 else 1, by
    split_ifs <;> norm_num [Set.mem_Ioi]⟩

private noncomputable abbrev coupledRun :=
  gameDynamics (n := fun _ : Fin 2 => 2) (fun _ => by decide) coupledCost coupledRate

-- Enumerating the four profiles gives loss zero on action 0, and the opponent's
-- probability of action 1 on action 1.
private theorem coupled_cost (p : Fin 2 → Fin 2 → ℝ) (i a : Fin 2) :
    pureCost (fun j s => (coupledCost j s).val) p i a =
      if a = 1 then p (if i = 0 then 1 else 0) 1 else 0 := by
  have ha : (univ : Finset (Fin 2)).erase 0 = {1} := by decide
  have hb : (univ : Finset (Fin 2)).erase 1 = {0} := by decide
  rw [pureCost_eq_sum_filter, sum_filter,
    ← (piFinTwoEquiv fun _ => Fin 2).symm.sum_comp, Fintype.sum_prod_type]
  fin_cases i <;> fin_cases a <;>
    norm_num [Fin.sum_univ_two, piFinTwoEquiv, ha, hb, coupledCost]

private theorem coupled_weight_action_zero (t : ℕ) (i : Fin 2) :
    (coupledRun t i).1.val 0 = 1 := by
  induction t with
  | zero => rw [gameDynamics_weight_zero]
  | succ t ih =>
    rw [gameDynamics_weight_succ, ih, coupled_cost]
    norm_num

private theorem coupled_prob_zero (i : Fin 2) : (coupledRun 0 i).2.weights 1 = 1 / 2 := by
  rw [gameDynamics_probability]
  norm_num [gameDynamics_weight_zero, Fin.sum_univ_two]

-- From the uniform profile both players see cost 1/2 on action 1. Their round-one
-- weights on that action are exp(-2 * 1/2) and exp(-1 * 1/2), respectively.
private theorem weight_a_one : (coupledRun 1 0).1.val 1 = exp (-1) := by
  rw [gameDynamics_weight_succ, gameDynamics_weight_zero, coupled_cost]
  norm_num [coupledRate, coupled_prob_zero]

private theorem weight_b_one : (coupledRun 1 1).1.val 1 = exp (-(1 / 2)) := by
  rw [gameDynamics_weight_succ, gameDynamics_weight_zero, coupled_cost]
  norm_num [coupledRate, coupled_prob_zero]

private theorem prob_a_one : (coupledRun 1 0).2.weights 1 = exp (-1) / (1 + exp (-1)) := by
  rw [gameDynamics_probability, Fin.sum_univ_two, coupled_weight_action_zero, weight_a_one]

private theorem prob_b_one :
    (coupledRun 1 1).2.weights 1 = exp (-(1 / 2)) / (1 + exp (-(1 / 2))) := by
  rw [gameDynamics_probability, Fin.sum_univ_two, coupled_weight_action_zero, weight_b_one]

-- The next update uses the opponent's round-one probability, not the initial 1/2.
example : (coupledRun 2 0).1.val 1 =
    exp (-1) * exp (-2 * (exp (-(1 / 2)) / (1 + exp (-(1 / 2))))) := by
  rw [gameDynamics_weight_succ, weight_a_one, coupled_cost]
  norm_num [coupledRate]
  exact prob_b_one

example : (coupledRun 2 1).1.val 1 =
    exp (-(1 / 2)) * exp (-(exp (-1) / (1 + exp (-1)))) := by
  rw [gameDynamics_weight_succ, weight_b_one, coupled_cost]
  norm_num [coupledRate]
  exact prob_a_one

-- An A-first sequential update would expose B to A's reduced action-1 probability.
-- With unit initial weight and rate 1, this would leave B with strictly more weight.
example : (coupledRun 1 1).1.val 1 <
    exp (-pureCost (fun i s => (coupledCost i s).val)
      (fun i a => if i = 0 then (coupledRun 1 i).2.weights a else (coupledRun 0 i).2.weights a)
      1 1) := by
  rw [weight_b_one, coupled_cost]
  norm_num [prob_a_one, exp_lt_exp]
  have he : exp (-1 : ℝ) < 1 := exp_lt_one_iff.mpr (by norm_num)
  have hd : 0 < 1 + exp (-1 : ℝ) := by positivity
  have h : exp (-1) / (1 + exp (-1)) < (1 : ℝ) / 2 :=
    (div_lt_iff₀ hd).mpr (by linarith)
  linarith

end Cslib.MachineLearning.Hedge
