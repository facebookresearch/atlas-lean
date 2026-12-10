/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import Domains.Economics.MechanismDesign.OptimalPersuasionRules
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Order.ConditionallyCompleteLattice.Finset
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

/-!
# Tests for optimal rules of persuasion with one verifiable aspect

Two aspects with values in `{0, 1}`; the listener should accept only the type `(1, 1)`, and the
four types are equally likely.

* The vector with value `1` at `(1, 1)` and `0` elsewhere solves the linear program, so some
  optimal mechanism makes exactly these mistakes, with weighted mistakes `1/4`, and no
  mechanism does better (`lPrinciple_and_exists_isOptimal_mistake_eq`).
* The fair random mechanism verifies each aspect of the claim `(1, 1)` with probability `1/2` and
  rejects every other claim. Its mistakes are `1/2` at `(1, 0)` and `(0, 1)` and `0` at the other
  two types, so it is optimal too.
* Every problem with positive weights has an optimal mechanism (parts 2 and 3 of
  `lPrinciple_and_exists_isOptimal_mistake_eq`).
-/

namespace DomainsTest.Economics.MechanismDesign.OptimalPersuasionRules

open Domains.Economics.MechanismDesign.OptimalPersuasionRules

-- Accept only the type `(1, 1)`.
private def acc : Set (Fin 2 × Fin 2) := {(1, 1)}

-- Equally likely types.
private noncomputable def wt : Fin 2 × Fin 2 → ℝ := fun _ => 1 / 4

-- Value `1` at `(1, 1)` and `0` elsewhere.
private noncomputable def κ₀ : Fin 2 × Fin 2 → ℝ := fun x => if x = (1, 1) then 1 else 0

private theorem sum_fin_two_prod (g : Fin 2 × Fin 2 → ℝ) :
    ∑ x, g x = g (0, 0) + g (0, 1) + g (1, 0) + g (1, 1) := by
  rw [Fintype.sum_prod_type]
  simp only [Fin.sum_univ_two]
  ring

private theorem κ₀_nonneg (x : Fin 2 × Fin 2) : 0 ≤ κ₀ x := by
  unfold κ₀
  split_ifs <;> norm_num

private theorem isSolution_κ₀ : IsSolution acc wt κ₀ := by
  refine ⟨⟨κ₀_nonneg, fun i t j s hij _ _ => ?_⟩, fun κ' hκ' => ?_⟩
  · have h : (i, j) = (1, 1) := hij
    have h₁ := κ₀_nonneg (i, s)
    have h₂ := κ₀_nonneg (t, j)
    have h₃ : κ₀ (i, j) = 1 := by simp [κ₀, h]
    linarith
  · have h := hκ'.2 1 0 1 0 rfl (by simp [acc]) (by simp [acc])
    have h₀₀ := hκ'.1 (0, 0)
    rw [sum_fin_two_prod, sum_fin_two_prod]
    simp only [wt, κ₀]
    norm_num
    linarith

private theorem exists_optimal :
    ∃ f : Fin 2 × Fin 2 → Lottery (Fin 2) (Fin 2), IsOptimal.{0, 0, 0, 0} acc wt f ∧
      mistake acc f = κ₀ :=
  (lPrinciple_and_exists_isOptimal_mistake_eq.{0, 0, 0, 0, 0} acc (fun _ => by norm_num [wt])).2.1
    κ₀ isSolution_κ₀

-- An optimal mechanism makes the mistakes `κ₀`, with weighted mistakes `1/4`.
example : ∃ f : Fin 2 × Fin 2 → Lottery (Fin 2) (Fin 2), IsOptimal.{0, 0, 0, 0} acc wt f ∧
    mistake acc f = κ₀ ∧ weightedMistake acc wt f = 1 / 4 := by
  obtain ⟨f, hopt, hf⟩ := exists_optimal
  refine ⟨f, hopt, hf, ?_⟩
  rw [weightedMistake, hf, sum_fin_two_prod]
  norm_num [wt, κ₀]

-- No mechanism has weighted mistakes below `1/4`.
example {M : Type} (g : M → Lottery (Fin 2) (Fin 2)) : 1 / 4 ≤ weightedMistake acc wt g := by
  obtain ⟨f, hopt, hf⟩ := exists_optimal
  have h := hopt M g
  rw [weightedMistake, hf, sum_fin_two_prod] at h
  norm_num [wt, κ₀] at h
  exact h

-- The fair random mechanism.
private noncomputable def fair (m : Fin 2 × Fin 2) : Lottery (Fin 2) (Fin 2) where
  prob₀ := if m = (1, 1) then 0 else 1
  prob₁ := if m = (1, 1) then 1 / 2 else 0
  prob₂ := if m = (1, 1) then 1 / 2 else 0
  accept₀ := false
  accept₁ x₁ := decide (x₁ = m.1)
  accept₂ x₂ := decide (x₂ = m.2)
  prob₀_nonneg := by split_ifs <;> norm_num
  prob₁_nonneg := by split_ifs <;> norm_num
  prob₂_nonneg := by split_ifs <;> norm_num
  prob₀_add_prob₁_add_prob₂ := by split_ifs <;> norm_num

-- Under the fair random mechanism the claim `(1, 1)` is a best message for every type.
private theorem iSup_fair (x : Fin 2 × Fin 2) :
    ⨆ m, (fair m).acceptProb x = (fair (1, 1)).acceptProb x := by
  refine le_antisymm (ciSup_le fun m => ?_)
    (le_ciSup (Set.finite_range fun m => (fair m).acceptProb x).bddAbove ((1, 1) : Fin 2 × Fin 2))
  by_cases hm : m = (1, 1)
  · rw [hm]
  · have h : (fair m).acceptProb x = 0 := by simp [fair, Lottery.acceptProb, hm]
    rw [h]
    exact (fair (1, 1)).acceptProb_nonneg x

-- The fair random mechanism also has weighted mistakes `1/4`.
example : weightedMistake acc wt fair = 1 / 4 := by
  have h₀₀ : mistake acc fair (0, 0) = 0 := by
    rw [mistake_of_notMem fair (by simp [acc]), iSup_fair]
    simp [fair, Lottery.acceptProb]
  have h₀₁ : mistake acc fair (0, 1) = 1 / 2 := by
    rw [mistake_of_notMem fair (by simp [acc]), iSup_fair]
    simp [fair, Lottery.acceptProb]
  have h₁₀ : mistake acc fair (1, 0) = 1 / 2 := by
    rw [mistake_of_notMem fair (by simp [acc]), iSup_fair]
    simp [fair, Lottery.acceptProb]
  have h₁₁ : mistake acc fair (1, 1) = 0 := by
    rw [mistake_of_mem fair (by simp [acc]), iSup_fair]
    norm_num [fair, Lottery.acceptProb]
  rw [weightedMistake, sum_fin_two_prod, h₀₀, h₀₁, h₁₀, h₁₁]
  norm_num [wt]

-- Every problem with positive weights has an optimal mechanism.
example {X₁ X₂ : Type} [Fintype X₁] [Fintype X₂] (A : Set (X₁ × X₂)) (p : X₁ × X₂ → ℝ)
    (hp : ∀ x, 0 < p x) : ∃ f : X₁ × X₂ → Lottery X₁ X₂, IsOptimal.{0, 0, 0, 0} A p f := by
  obtain ⟨-, h₂, -, κ, hκ⟩ := lPrinciple_and_exists_isOptimal_mistake_eq.{0, 0, 0, 0, 0} A hp
  obtain ⟨f, hf, -⟩ := h₂ κ hκ
  exact ⟨f, hf⟩

end DomainsTest.Economics.MechanismDesign.OptimalPersuasionRules
