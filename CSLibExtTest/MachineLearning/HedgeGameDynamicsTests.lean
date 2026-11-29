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

-- A pays 1 only at (1,1); B pays 1 whenever it plays 1. Their rates are 2 and 1 respectively.
private noncomputable def coupledCost (i : Fin 2) (s : Fin 2 → Fin 2) : Set.Icc (-1 : ℝ) 1 :=
  ⟨if s 1 = 1 ∧ (i = 1 ∨ s 0 = 1) then 1 else 0, by
    split_ifs <;> norm_num [Set.mem_Icc]⟩

private noncomputable def coupledRate (i : Fin 2) : Set.Ioi (0 : ℝ) :=
  ⟨if i = 0 then 2 else 1, by
    split_ifs <;> norm_num [Set.mem_Ioi]⟩

private noncomputable abbrev coupledRun :=
  gameDynamics (n := fun _ : Fin 2 => 2) (fun _ => by decide) coupledCost coupledRate

private theorem cost_a (p : Fin 2 → Fin 2 → ℝ) :
    pureCost (fun i s => (coupledCost i s).val) p 0 1 = p 1 1 := by
  have he : (univ : Finset (Fin 2)).erase 0 = {1} := by decide
  rw [pureCost_eq_sum_filter, sum_filter,
    ← (piFinTwoEquiv fun _ => Fin 2).symm.sum_comp, Fintype.sum_prod_type]
  norm_num [Fin.sum_univ_two, piFinTwoEquiv, he, coupledCost]

private theorem cost_b (p : Fin 2 → StdSimplex ℝ (Fin 2)) (a : Fin 2) :
    pureCost (fun i s => (coupledCost i s).val) (fun i => (p i).weights) 1 a =
      if a = 1 then 1 else 0 := by
  have he : (univ : Finset (Fin 2)).erase 1 = {0} := by decide
  rw [pureCost_eq_sum_filter, sum_filter,
    ← (piFinTwoEquiv fun _ => Fin 2).symm.sum_comp, Fintype.sum_prod_type]
  have hp := StdSimplex.total_of_fintype (p 0)
  fin_cases a <;> norm_num [Fin.sum_univ_two, piFinTwoEquiv, he, coupledCost] at hp ⊢

private theorem prob_b_zero : (coupledRun 0 1).2.weights 1 = 1 / 2 := by
  rw [gameDynamics_probability]
  norm_num [gameDynamics_weight_zero, Fin.sum_univ_two]

private theorem prob_b_one : (coupledRun 1 1).2.weights 1 = exp (-1) / (1 + exp (-1)) := by
  rw [gameDynamics_probability, Fin.sum_univ_two]
  simp only [gameDynamics_weight_succ, gameDynamics_weight_zero, cost_b]
  norm_num [coupledRate]

-- A first sees B's uniform mix, so its action 1 has cost 1/2 and gets factor exp(-2 * 1/2).
private theorem weight_a_one : (coupledRun 1 0).1.val 1 = exp (-1) := by
  rw [gameDynamics_weight_succ, gameDynamics_weight_zero, cost_a, prob_b_zero]
  norm_num [coupledRate]

-- In round 1 it instead sees B's updated probability on action 1. The old weight is retained
-- and multiplied by the second factor. The expected value would differ with stale or sequential
-- updates.
example : (coupledRun 2 0).1.val 1 =
    exp (-1) * exp (-2 * (exp (-1) / (1 + exp (-1)))) := by
  rw [gameDynamics_weight_succ, weight_a_one, cost_a, prob_b_one]
  norm_num [coupledRate]

end Cslib.MachineLearning.Hedge
