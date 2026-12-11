/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import Domains.Economics.BinaryContracts
import Mathlib.Data.Fin.VecNotation
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Exercises for binary linear dominance

Compute payments and best responses with two efforts; compare failure-heavy,
flat and excessive wages, including a zero-reward model. Then distinguish
nonimplementability from a strict profit gap in three-outcome models.
-/

namespace DomainsTest.Economics.BinaryContracts

open Domains.Economics.HiddenAction Domains.Economics.BinaryContracts
open MathlibExt.Economics.ExpectedUtility

private noncomputable def binary (r costly : ℝ) (hc : 0 ≤ costly) : Model Bool (Fin 2) where
  law a :=
    let p : Fin 2 → ℝ := if a then ![1 / 4, 3 / 4] else ![3 / 4, 1 / 4]
    { weights := Finsupp.equivFunOnFinite.symm p
      nonneg := by
        intro o
        change 0 ≤ _
        rw [Finsupp.equivFunOnFinite_symm_apply_apply]
        cases a <;> fin_cases o <;> norm_num [p, Fin.isValue, Matrix.cons_val, Matrix.cons_val_succ]
      total := by
        rw [Finsupp.sum_fintype _ _ (by simp)]
        simp only [Finsupp.equivFunOnFinite_symm_apply_apply, Fin.sum_univ_two]
        cases a <;> norm_num [p] }
  cost a := if a then costly else 0
  cost_nonneg a := by
    cases a
    · simp
    · exact hc
  reward := ![0, r]

private noncomputable def effort (r : ℝ) : Model Bool (Fin 2) := binary r 1 (by norm_num)

private theorem effort_u (r : ℝ) (w : Fin 2 → ℝ) :
    (effort r).agentUtility w false = w 0 + (w 1 - w 0) / 4 ∧
    (effort r).agentUtility w true = w 0 + 3 * (w 1 - w 0) / 4 - 1 := by
  simp [effort, binary, Model.agentUtility, payment_fin_two]
  constructor <;> ring

private theorem effort_v (r : ℝ) (w : Fin 2 → ℝ) :
    (effort r).profit w false = r / 4 - (w 0 + (w 1 - w 0) / 4) ∧
    (effort r).profit w true = 3 * r / 4 - (w 0 + 3 * (w 1 - w 0) / 4) := by
  simp [effort, binary, Model.profit, payment_fin_two]
  constructor <;> ring

private theorem effort_ll (w : Fin 2 → ℝ) (h₀ : 0 ≤ w 0) (h₁ : 0 ≤ w 1) :
    Model.LimitedLiability w := by
  intro o
  fin_cases o
  · exact h₀
  · exact h₁

private theorem zero_strict (r : ℝ) : (effort r).StrictlyImplements
    (linearWage (effort r) 0) false := by
  intro j hj
  cases j
  · contradiction
  · rw [(effort_u _ _).1, (effort_u _ _).2]
    norm_num [linearWage]

-- Failure-heavy wages have negative spread. The zero contract keeps the cheap action
-- and raises profit from `1/4` to `1`.
example : (effort 4).Selected ![1, 0] false ∧ (effort 4).profit ![1, 0] false = 1 / 4 := by
  constructor
  · apply (effort 4).selected_of_strict
    intro j hj
    cases j
    · contradiction
    · rw [(effort_u _ _).1, (effort_u _ _).2]
      norm_num
  · rw [(effort_v _ _).1]
    norm_num

example : (effort 4).Selected (linearWage (effort 4) 0) false ∧
    (effort 4).profit (linearWage (effort 4) 0) false = 1 := by
  refine ⟨(effort 4).selected_of_strict (zero_strict 4), ?_⟩
  rw [(effort_v _ _).1]
  norm_num [linearWage]

-- With equal wages and equal costs, the old weak response need not be favorable.
example : (binary 4 0 le_rfl).BestResponse ![1, 1] false ∧
    ¬ (binary 4 0 le_rfl).Selected ![1, 1] false := by
  let M := binary 4 0 le_rfl
  have h (a : Bool) : M.agentUtility ![1, 1] a = 1 := by
    unfold Model.agentUtility
    rw [payment_fin_two]
    cases a <;> norm_num [M, binary]
  refine ⟨fun a => by rw [h, h], fun hs => ?_⟩
  have hp := hs.2 true fun a => by rw [h, h]
  norm_num [Model.profit, payment_fin_two, M, binary] at hp

-- With a bonus exactly at the IC threshold and a positive failure wage,
-- both actions maximize agent utility; the favorable tie rule chooses high effort.
example : (effort 4).BestResponse ![1, 3] false ∧ (effort 4).Selected ![1, 3] true ∧
    (effort 4).profit ![1, 3] true = 1 / 2 := by
  have h : (effort 4).agentUtility ![1, 3] false = (effort 4).agentUtility ![1, 3] true := by
    rw [(effort_u _ _).1, (effort_u _ _).2]
    norm_num
  refine ⟨?_, ⟨?_, ?_⟩, ?_⟩
  · intro a
    cases a
    · exact le_rfl
    · exact h.ge
  · intro a
    cases a
    · exact h.le
    · exact le_rfl
  · intro a _
    cases a
    · rw [(effort_v _ _).1, (effort_v _ _).2]
      norm_num
    · exact le_rfl
  · rw [(effort_v _ _).2]
    norm_num

-- A spread larger than realized reward can still induce costly effort, but loses money.
example : (effort 4).Selected ![0, 5] true ∧ (effort 4).profit ![0, 5] true = -3 / 4 := by
  constructor
  · apply (effort 4).selected_of_strict
    intro j hj
    cases j
    · rw [(effort_u _ _).1, (effort_u _ _).2]
      norm_num
    · contradiction
  · rw [(effort_v _ _).2]
    norm_num

-- When both rewards are zero, a flat positive wage burns money and no division by
-- reward is permissible. The actual optimal share theorem still applies.
example : ∃ α ∈ Set.Icc (0 : ℝ) 1, ∃ a,
    (effort 0).Selected (linearWage (effort 0) α) a ∧
      (effort 0).profit ![1, 1] false < (effort 0).profit (linearWage (effort 0) α) a := by
  obtain ⟨α, hα, a, ha, _, hmax⟩ :=
    exists_optimal_linear_contract (effort 0) (by rfl) (by norm_num [effort, binary])
  have hcompare : (effort 0).profit ![1, 1] false <
      (effort 0).profit (linearWage (effort 0) 0) false := by
    rw [(effort_v _ _).1, (effort_v _ _).1]
    norm_num [linearWage]
  have hll : Model.LimitedLiability (linearWage (effort 0) 0) :=
    effort_ll _ (by simp [linearWage]) (by simp [linearWage])
  have hbr := ((effort 0).selected_of_strict (zero_strict 0)).1
  exact ⟨α, hα, a, ha, hcompare.trans_le (hmax _ hll _ hbr)⟩

-- The input response may lose the favorable tie. A zero-cost action still guarantees
-- participation at outside utility zero for the new selected response.
example : ∃ α ∈ Set.Icc (0 : ℝ) 1, ∃ a,
    (effort 4).Selected (linearWage (effort 4) α) a ∧
    (effort 4).Participates 0 (linearWage (effort 4) α) a ∧
    (effort 4).profit ![1, 3] false ≤ (effort 4).profit (linearWage (effort 4) α) a := by
  have h : (effort 4).BestResponse ![1, 3] false := by
    intro a
    cases a
    · exact le_rfl
    · rw [(effort_u _ _).1, (effort_u _ _).2]
      norm_num
  obtain ⟨α, hα, a, ha, hle⟩ := exists_linear_dominating (effort 4) rfl
    (by norm_num [effort, binary]) (effort_ll ![1, 3] (by norm_num) (by norm_num)) h
  have hll : Model.LimitedLiability (linearWage (effort 4) α) := by
    apply limitedLiability_linearWage _ hα.1
    intro o
    fin_cases o <;> norm_num [effort, binary, Fin.isValue, Matrix.cons_val, Matrix.cons_val_succ]
  exact ⟨α, hα, a, ha, (effort 4).participates_of_zero_cost hll (z := false) rfl ha.1, hle⟩

-- A separate three-outcome instance: target (action 1) and rival (action 2) have the same
-- expected reward `1/2`, but the target has higher cost. Action 0 does nothing.
private noncomputable def equalMeanModel : Model (Fin 3) (Fin 3) where
  law a :=
    let p : Fin 3 → ℝ := ![![1, 0, 0], ![1 / 2, 1 / 2, 0], ![3 / 4, 0, 1 / 4]] a
    { weights := Finsupp.equivFunOnFinite.symm p
      nonneg := by
        intro o
        change 0 ≤ _
        rw [Finsupp.equivFunOnFinite_symm_apply_apply]
        fin_cases a <;> fin_cases o <;>
          norm_num [p, Fin.isValue, Matrix.cons_val, Matrix.cons_val_succ]
      total := by
        rw [Finsupp.sum_fintype _ _ (by simp)]
        simp only [Finsupp.equivFunOnFinite_symm_apply_apply, Fin.sum_univ_three]
        fin_cases a <;> norm_num [p, Fin.isValue, Matrix.cons_val, Matrix.cons_val_succ] }
  cost := ![0, 1 / 4, 0]
  cost_nonneg a := by
    fin_cases a <;> norm_num [Fin.isValue, Matrix.cons_val, Matrix.cons_val_succ]
  reward := ![0, 1, 2]

-- A signal-specific wage strictly implements the target; no linear wage does, even weakly.
example : Model.LimitedLiability (![0, 3 / 4, 0] : Fin 3 → ℝ) ∧
    equalMeanModel.StrictlyImplements ![0, 3 / 4, 0] 1 ∧
    ∀ α : ℝ, ¬ equalMeanModel.BestResponse (linearWage equalMeanModel α) 1 := by
  refine ⟨?_, ?_, ?_⟩
  · intro o
    fin_cases o <;> norm_num [Fin.isValue, Matrix.cons_val, Matrix.cons_val_succ]
  · intro a ha
    fin_cases a <;>
      norm_num [Model.agentUtility, Model.payment, expectedUtility, equalMeanModel,
        Fin.sum_univ_three, Fin.isValue, Matrix.cons_val, Matrix.cons_val_succ] at *
  · intro α h
    have hic := h 2
    simp only [Model.agentUtility, payment_linearWage] at hic
    norm_num [Model.payment, expectedUtility, equalMeanModel, Fin.sum_univ_three] at hic

-- The two success signals pay the principal equally. The selective wage pays only on signal 1
-- and earns 3/4 at the costly action; signal_profit_gap establishes favorable selection.
example : signalModel.reward 1 = signalModel.reward 2 ∧ signalBonus 2 = 0 ∧
    signalModel.profit signalBonus true = 3 / 4 := by
  exact ⟨rfl, rfl, signal_profit_gap.2.2.1⟩

-- Zero share attains 1/2; signal_linear_profit_le gives the upper bound for every bounded share.
example : signalModel.Selected (linearWage signalModel 0) false ∧
    signalModel.profit (linearWage signalModel 0) false = 1 / 2 := by
  constructor
  · apply signalModel.selected_of_strict
    intro j hj
    cases j
    · contradiction
    · norm_num [Model.agentUtility, payment_linearWage, signalModel]
  · rw [Model.profit, payment_linearWage, zero_mul, sub_zero]
    norm_num [Model.payment, expectedUtility, signalModel, Fin.sum_univ_three]

-- The profit gap survives without favorable tie-breaking if the selective bonus is raised
-- to `3/8`: the costly action then strictly wins and yields `5/8`.
example : signalModel.StrictlyImplements ![0, 3 / 8, 0] true ∧
    signalModel.profit ![0, 3 / 8, 0] true = 5 / 8 := by
  constructor
  · intro j hj
    cases j
    · norm_num [Model.agentUtility, Model.payment, expectedUtility, signalModel,
        Fin.sum_univ_three]
    · contradiction
  · norm_num [Model.profit, Model.payment, expectedUtility, signalModel, Fin.sum_univ_three]

-- Without limited liability or a participation constraint, a negative constant wage beats 3/4.
example : ¬ Model.LimitedLiability (fun _ : Fin 3 => (-1 : ℝ)) ∧
    signalModel.BestResponse (fun _ => -1) false ∧
    signalModel.profit (fun _ => -1) false = 3 / 2 := by
  refine ⟨fun h => (by norm_num : ¬ (0 : ℝ) ≤ -1) (h 0), ?_, ?_⟩
  · intro a
    cases a <;> norm_num [Model.agentUtility, Model.payment_const, signalModel]
  · rw [Model.profit, Model.payment_const]
    norm_num [Model.payment, expectedUtility, signalModel, Fin.sum_univ_three]

end DomainsTest.Economics.BinaryContracts
