/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.GameTheory.ApproximateCore
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Tactic.NormNum

open Finset
open MathlibExt.GameTheory.ShapleyValue
open MathlibExt.GameTheory.BondarevaShapleyWanted
open MathlibExt.GameTheory.ApproximateCore

open Classical in
private noncomputable def twoAgentCosts : CoopGame (Fin 2) where
  charFun S := if (0 : Fin 2) ∈ S then (if (1 : Fin 2) ∈ S then 4 else 1)
    else if (1 : Fin 2) ∈ S then 1 else 0
  empty := by simp

-- Each singleton costs `1` and the grand coalition costs `4`.
-- Charging each player `1` meets the half-budget and every coalition bound.
example : IsGammaCore twoAgentCosts (1 / 2) (fun _ => 1) := by
  constructor
  · norm_num [twoAgentCosts, Fin.sum_univ_two]
  · intro S
    have hcoalitions : ∀ T : Finset (Fin 2), T = ∅ ∨ T = {0} ∨ T = {1} ∨ T = univ := by decide
    rcases hcoalitions S with rfl | rfl | rfl | rfl <;>
      norm_num [twoAgentCosts, show (0 : Fin 2) ≠ 1 by decide, show (1 : Fin 2) ≠ 0 by decide]

example : ¬ IsGammaCore twoAgentCosts 1 (fun _ => 1) := by
  intro h
  have hbudget := h.budgetBalance
  norm_num [twoAgentCosts, Fin.sum_univ_two] at hbudget

-- Meeting the budget is not enough if a singleton is overcharged.
example : ¬ IsGammaCore twoAgentCosts (1 / 2) (fun _ => 2) := by
  intro h
  have hsingleton := h.noOvercharge {0}
  norm_num [twoAgentCosts, show (1 : Fin 2) ≠ 0 by decide] at hsingleton

open Classical in
private noncomputable def rebateCosts : CoopGame (Fin 1) where
  charFun S := if (0 : Fin 1) ∈ S then -2 else 0
  empty := by simp

private theorem rebate_noOvercharge (S : Finset (Fin 1)) :
    (∑ _j ∈ S, (-2 : ℝ)) ≤ rebateCosts.charFun (S : Set (Fin 1)) := by
  have hcoalitions : ∀ T : Finset (Fin 1), T = ∅ ∨ T = univ := by decide
  rcases hcoalitions S with rfl | rfl <;> norm_num [rebateCosts]

-- A negative cost can admit negative shares even when the factor is greater than `1`.
example : IsGammaCore rebateCosts 2 (fun _ => -2) := by
  exact ⟨by norm_num [rebateCosts, Fin.sum_univ_one], rebate_noOvercharge⟩

-- Client: use the `1`-core API to obtain the worth-side core allocation.
example : IsCoreAllocation
    ⟨fun S => -rebateCosts.charFun S, by simp only [rebateCosts.empty, neg_zero]⟩
    (fun _ => -(-2 : ℝ)) := by
  apply (isGammaCore_one_iff_isCoreAllocation rebateCosts (fun _ => -2)).mp
  exact ⟨by norm_num [rebateCosts, Fin.sum_univ_one], rebate_noOvercharge⟩

example (c : CoopGame (Fin 0)) (γ : ℝ) (α : Fin 0 → ℝ) : IsGammaCore c γ α := by
  have huniv : (Set.univ : Set (Fin 0)) = ∅ := Subsingleton.elim _ _
  constructor
  · simp [huniv, c.empty]
  · intro S
    have hS : S = ∅ := Subsingleton.elim _ _
    simp [hS, c.empty]

private theorem twoAgentIncidenceSum (w : Finset (Fin 2) → ℝ) (j : Fin 2) :
    ∑ S ∈ univ.filter (fun S => j ∈ S), w S = w {j} + w univ := by
  have sets : ∀ i : Fin 2, univ.filter (fun S : Finset (Fin 2) => i ∈ S) = {{i}, univ} := by
    decide
  have hne : ∀ i : Fin 2, ({i} : Finset (Fin 2)) ≠ univ := by decide
  rw [sets j, sum_pair (hne j)]

private noncomputable def singletonWeights (S : Finset (Fin 2)) : ℝ := if S.card = 1 then 1 else 0

-- The singleton partition is integral and covers each agent exactly once.
example : IsIntegralBalancedWeights singletonWeights := by
  refine ⟨⟨by norm_num [singletonWeights], fun S => ?_, fun j => ?_⟩, fun S => ?_⟩
  · by_cases hS : S.card = 1 <;> norm_num [singletonWeights, hS]
  · rw [twoAgentIncidenceSum]
    norm_num [singletonWeights]
  · by_cases hS : S.card = 1 <;> simp [singletonWeights, hS]

private noncomputable def fractionalWeights (S : Finset (Fin 2)) : ℝ :=
  if S = ∅ then 0 else 1 / 2

example : IsBalancedWeights fractionalWeights ∧ ¬ IsIntegralBalancedWeights fractionalWeights := by
  constructor
  · refine ⟨by simp [fractionalWeights], fun S => ?_, fun j => ?_⟩
    · by_cases hS : S = ∅ <;> norm_num [fractionalWeights, hS]
    · rw [twoAgentIncidenceSum]
      norm_num [fractionalWeights, Finset.univ_nonempty.ne_empty]
  · intro h
    have hvalue := h.zeroOrOne {0}
    norm_num [fractionalWeights] at hvalue

private noncomputable def doubleWeights (S : Finset (Fin 2)) : ℝ := if S = ∅ then 0 else 1

-- An agent belongs to its singleton and the grand coalition, so both weights cannot be `1`.
example : ¬ IsBalancedWeights doubleWeights := by
  intro h
  have hcover := h.coverage 0
  rw [twoAgentIncidenceSum] at hcover
  norm_num [doubleWeights, Finset.univ_nonempty.ne_empty] at hcover

-- A negative grand-coalition weight is rejected, even if the agents' coverage sums would be one.
example : ¬ IsBalancedWeights (fun S : Finset (Fin 2) =>
    if S = ∅ then 0 else if S = univ then -1 else 2) := by
  intro h
  have hgrand := h.nonneg univ
  norm_num [Finset.univ_nonempty.ne_empty] at hgrand

-- The empty-coalition convention still applies with no agents.
example : IsIntegralBalancedWeights (fun _ : Finset (Fin 0) => 0) := by
  refine ⟨⟨rfl, fun _ => le_rfl, ?_⟩, fun _ => Or.inl rfl⟩
  exact fun j => Fin.elim0 j

example : ¬ IsBalancedWeights (fun _ : Finset (Fin 0) => 1) := by
  intro h
  have hempty := h.empty
  norm_num at hempty
