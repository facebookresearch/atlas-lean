/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Domains.Economics.LinearFisherMarket

import Mathlib.Tactic

open MathlibExt.Economics LinearFisherMarket Matrix

/-- One buyer, one good, budget `1`, utility `1` for the good. -/
def tinyMarket : LinearFisherMarket (Fin 1) (Fin 1) where
  budget _ := 1
  utility _ _ := 1
  budget_pos _ := one_pos
  utility_nonneg _ _ := zero_le_one
  exists_valued_good _ := ⟨0, one_pos⟩
  exists_valuing_buyer _ := ⟨0, one_pos⟩

theorem tiny_budget (i : Fin 1) : tinyMarket.budget i = 1 := rfl

theorem tiny_utility (i j : Fin 1) : tinyMarket.utility i j = 1 := rfl

theorem dot_one (v : Fin 1 → ℝ) : (fun _ => (1 : ℝ)) ⬝ᵥ v = v 0 := by
  show ∑ i : Fin 1, (1 : ℝ) * v i = v 0
  simp

theorem utility_dot (i : Fin 1) (y : Fin 1 → ℝ) : tinyMarket.utility i ⬝ᵥ y = y 0 := by
  show ∑ j : Fin 1, tinyMarket.utility i j * y j = y 0
  simp [tiny_utility]

/-- Price `1` with the whole good to the only buyer is an equilibrium of the tiny market. -/
theorem tiny_isEquilibrium : tinyMarket.IsEquilibrium (fun _ => 1) (fun _ _ => 1) := by
  refine ⟨fun _ => zero_le_one, ⟨fun _ _ => zero_le_one, fun j => by simp⟩, ?_,
    fun j _ => by simp⟩
  intro i
  constructor
  · constructor
    · intro j
      simp
    · rw [dot_one, tiny_budget]
  · intro y hy
    obtain ⟨hy0, hyle⟩ := hy
    rw [dot_one, tiny_budget] at hyle
    show tinyMarket.utility i ⬝ᵥ y ≤ tinyMarket.utility i ⬝ᵥ (fun _ => 1)
    rw [utility_dot, utility_dot]
    exact hyle

/-- The tiny market's equilibrium satisfies the three conditions, through the agreement
theorem at the positive price `1`. -/
example : tinyMarket.SatisfiesEquilibriumConditions (fun _ => 1) (fun _ _ => 1) :=
  (isEquilibrium_iff_satisfiesEquilibriumConditions (M := tinyMarket)
    (fun _ => one_pos)).mp tiny_isEquilibrium

/-- Equilibrium prices in the tiny market are positive, as `IsEquilibrium.price_pos`
requires. -/
example : 0 < (fun _ : Fin 1 => (1 : ℝ)) 0 :=
  tiny_isEquilibrium.price_pos 0

/-- The Eisenberg–Gale objective of the tiny market at the whole-good allocation is `0`:
`1 * log 1`. -/
example : tinyMarket.eisenbergGaleObjective (fun _ _ => 1) = 0 := by
  simp [LinearFisherMarket.eisenbergGaleObjective, utility_dot, tiny_budget]

/-- Some feasible allocation of the tiny market gives the buyer positive utility, as in
`exists_isFeasible_forall_pos`. -/
example : ∃ x : Fin 1 → Fin 1 → ℝ, IsFeasible x ∧
    ∀ i, 0 < tinyMarket.utility i ⬝ᵥ x i :=
  tinyMarket.exists_isFeasible_forall_pos

#print axioms LinearFisherMarket.IsEquilibrium.price_pos
#print axioms LinearFisherMarket.SatisfiesEquilibriumConditions.price_pos
#print axioms LinearFisherMarket.isEquilibrium_iff_satisfiesEquilibriumConditions
#print axioms LinearFisherMarket.exists_isFeasible_forall_pos
