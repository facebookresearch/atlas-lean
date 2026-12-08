/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.GameTheory.ShapleyValueAxiomBridges
import Mathlib.Tactic.NormNum

open MathlibExt.GameTheory.ShapleyValue Finset

namespace MathlibExtTest.GameTheory.ShapleyValueAxiomBridges

/-- Three players with dividends `1` on `{0, 1}`, `2` on `{0, 1, 2}` and `−1` on `{2}`. -/
noncomputable def game : CoopGame (Fin 3) :=
  unanimity {0, 1} + (2 : ℝ) • unanimity univ + (-1 : ℝ) • unanimity {2}

open scoped Classical in
theorem game_charFun (S : Set (Fin 3)) :
    game.charFun S =
      (if (0 : Fin 3) ∈ S ∧ (1 : Fin 3) ∈ S then 1 else 0) +
        2 * (if (0 : Fin 3) ∈ S ∧ (1 : Fin 3) ∈ S ∧ (2 : Fin 3) ∈ S then 1 else 0) -
        (if (2 : Fin 3) ∈ S then 1 else 0) := by
  simp only [game, charFun_add, charFun_smul]
  rw [unanimity_charFun (by decide), unanimity_charFun (by decide),
    unanimity_charFun (by decide)]
  have hu : ((univ : Finset (Fin 3)) : Set (Fin 3)) = {0, 1, 2} := by
    ext x; fin_cases x <;> simp
  simp only [coe_insert, coe_singleton, hu, Set.insert_subset_iff, Set.singleton_subset_iff]
  ring

/-! ### Proposition: interchangeable iff a transposition fixes the game -/

-- Swapping `0` and `1` fixes every worth, so the two players are interchangeable.
theorem swap01_invariant (S : Set (Fin 3)) :
    game.charFun (Equiv.swap 0 1 '' S) = game.charFun S := by
  have hmem : ∀ x : Fin 3, x ∈ Equiv.swap 0 1 '' S ↔ Equiv.swap 0 1 x ∈ S := by
    intro x
    rw [Equiv.image_eq_preimage_symm, Equiv.symm_swap, Set.mem_preimage]
  rw [game_charFun, game_charFun, hmem, hmem, hmem, Equiv.swap_apply_left,
    Equiv.swap_apply_right, Equiv.swap_apply_of_ne_of_ne (by decide) (by decide)]
  split_ifs <;> first | rfl | tauto

example : AreInterchangeable game 0 1 :=
  areInterchangeable_iff_charFun_swap_image.mpr swap01_invariant

-- The bridge feeds the existing symmetry axiom: the two players get equal Shapley payoffs.
example : shapleyFormula game 0 = shapleyFormula game 1 :=
  shapleyFormula_eq_of_areInterchangeable
    (areInterchangeable_of_charFun_swap_image swap01_invariant)

-- Players `0` and `2` are not interchangeable: they add `1` and `−1` to `{1}`.
example : ¬ AreInterchangeable game 0 2 := by
  intro h
  have := h {1} (by simp) (by simp)
  norm_num [game_charFun, Set.mem_insert_iff] at this

-- The same failure through the bridge: swapping `0` and `2` changes the worth of `{0, 1}`.
example : ¬ AreInterchangeable game 0 2 := by
  rw [areInterchangeable_iff_charFun_swap_image]
  intro h
  have himg : Equiv.swap (0 : Fin 3) 2 '' {0, 1} = {2, 1} := by
    rw [Set.image_insert_eq, Set.image_singleton, Equiv.swap_apply_left,
      Equiv.swap_apply_of_ne_of_ne (by decide) (by decide)]
  have := h {0, 1}
  rw [himg] at this
  norm_num [game_charFun, Set.mem_insert_iff] at this

-- Every player is interchangeable with itself; the transposition is the identity.
example (v : CoopGame (Fin 3)) (i : Fin 3) : AreInterchangeable v i i :=
  areInterchangeable_of_charFun_swap_image fun S => by
    rw [Equiv.swap_self, Equiv.coe_refl, Set.image_id]

/-! ### Theorem: the Shapley value from the dividends -/

theorem mobiusCoeff_game (T : Finset (Fin 3)) :
    mobiusCoeff game T =
      (if T = {0, 1} then 1 else 0) + 2 * (if T = univ then 1 else 0) -
        (if T = {2} then 1 else 0) := by
  simp only [game, mobiusCoeff_add, mobiusCoeff_smul]
  rw [mobiusCoeff_unanimity (by decide), mobiusCoeff_unanimity (by decide),
    mobiusCoeff_unanimity (by decide)]
  ring

theorem coalitions_with_zero :
    (univ : Finset (Fin 3)).powerset.filter (fun T => (0 : Fin 3) ∈ T) =
      {{0}, {0, 1}, {0, 2}, univ} := by
  decide

theorem coalitions_with_two :
    (univ : Finset (Fin 3)).powerset.filter (fun T => (2 : Fin 3) ∈ T) =
      {{2}, {0, 2}, {1, 2}, univ} := by
  decide

-- `φ₀ = 1/2 + 2/3 = 7/6`: half of the pair's dividend and a third of the grand dividend.
example : shapleyFormula game 0 = 7 / 6 := by
  rw [shapleyFormula_eq_sum_mobiusCoeff_div, coalitions_with_zero]
  simp only [mobiusCoeff_game]
  rw [sum_insert (by decide), sum_insert (by decide), sum_insert (by decide), sum_singleton]
  simp (config := { decide := true })
  norm_num

-- `φ₂ = 2/3 − 1 = −1/3`: a negative dividend gives a negative payoff.
example : shapleyFormula game 2 = -1 / 3 := by
  rw [shapleyFormula_eq_sum_mobiusCoeff_div, coalitions_with_two]
  simp only [mobiusCoeff_game]
  rw [sum_insert (by decide), sum_insert (by decide), sum_insert (by decide), sum_singleton]
  simp (config := { decide := true })
  norm_num

-- Summing every dividend divided by its size, over all coalitions, does not give a player's
-- payoff: here it gives `1/2 + 2/3 − 1 = 1/6`, while `φ₀ = 7/6`.
example : ∑ T ∈ (univ : Finset (Fin 3)).powerset, mobiusCoeff game T / (T.card : ℝ) = 1 / 6 := by
  have hp : (univ : Finset (Fin 3)).powerset =
      {∅, {0}, {1}, {2}, {0, 1}, {0, 2}, {1, 2}, univ} := by decide
  simp only [hp, mobiusCoeff_game]
  rw [sum_insert (by decide), sum_insert (by decide), sum_insert (by decide),
    sum_insert (by decide), sum_insert (by decide), sum_insert (by decide),
    sum_insert (by decide), sum_singleton]
  simp (config := { decide := true })
  norm_num

end MathlibExtTest.GameTheory.ShapleyValueAxiomBridges
