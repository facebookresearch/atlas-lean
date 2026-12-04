/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.GameTheory.PopulationContest
import Mathlib.Tactic

/-! Tests for `MathlibExt.GameTheory.PopulationContest`:

* **a contest without advantages**: with `adv = 0` on the positive reals, every profile is a
  Nash equilibrium and every positive real is an equilibrium strategy, so the hypotheses of the
  characterization are satisfiable with `W = ⊤`;
* **sums**: the sum of the equilibrium strategies `1` and `2` of that contest is one;
* **the pooled population** of the other players and its invariance under a deviation. -/

namespace MathlibExtTest.GameTheory.PopulationContest

open MathlibExt.GameTheory MathlibExt.GameTheory.PopulationContest

private instance : Nonempty (Set.Ioi (0 : ℝ)) := ⟨⟨1, one_pos⟩⟩

private lemma ioi_add : ∀ x ∈ Set.Ioi (0 : ℝ), ∀ y ∈ Set.Ioi (0 : ℝ), x + y ∈ Set.Ioi 0 :=
  fun _ hx _ hy ↦ add_pos hx hy

private lemma ioi_mass : ∀ x ∈ Set.Ioi (0 : ℝ), 0 < (LinearMap.id : ℝ →ₗ[ℝ] ℝ) x :=
  fun _ hx ↦ hx

private lemma zero_adv : ∀ x : ℝ, (0 : ℝ →ₗ[ℝ] ℝ →ₗ[ℝ] ℝ) x x = 0 := fun _ ↦ rfl

private lemma zero_unbeatable : ∀ O ∈ Set.Ioi (0 : ℝ),
    IsUnbeatable (Set.Ioi 0) (0 : ℝ →ₗ[ℝ] ℝ →ₗ[ℝ] ℝ) O ↔ O ∈ (⊤ : Submodule ℝ ℝ) :=
  fun _ _ ↦ ⟨fun _ ↦ Submodule.mem_top, fun _ _ _ ↦ le_rfl⟩

/-- Without advantages, every profile of three players is a Nash equilibrium. -/
example (σ : Fin 3 → Set.Ioi (0 : ℝ)) :
    (game (Set.Ioi 0) LinearMap.id (0 : ℝ →ₗ[ℝ] ℝ →ₗ[ℝ] ℝ) 3).IsNash σ :=
  (isNash_iff_forall_mem ioi_add ioi_mass zero_adv ⊤ zero_unbeatable (by norm_num) σ).mpr
    fun _ ↦ Submodule.mem_top

/-- Without advantages, `5` is an equilibrium strategy of the two-player game. -/
example : IsEquilibriumStrategy (Set.Ioi (0 : ℝ)) LinearMap.id (0 : ℝ →ₗ[ℝ] ℝ →ₗ[ℝ] ℝ) 2 5 :=
  (isEquilibriumStrategy_iff ioi_add ioi_mass zero_adv ⊤ zero_unbeatable le_rfl 5).mpr
    ⟨by norm_num, Submodule.mem_top⟩

/-- Without advantages, `0` is no equilibrium strategy: it is not admissible. -/
example : ¬ IsEquilibriumStrategy (Set.Ioi (0 : ℝ)) LinearMap.id (0 : ℝ →ₗ[ℝ] ℝ →ₗ[ℝ] ℝ) 2 0 :=
  fun h ↦ lt_irrefl (0 : ℝ)
    ((isEquilibriumStrategy_iff ioi_add ioi_mass zero_adv ⊤ zero_unbeatable le_rfl 0).mp h).1

/-- The sum of the equilibrium strategies `1` and `2` is an equilibrium strategy. -/
example : IsEquilibriumStrategy (Set.Ioi (0 : ℝ)) LinearMap.id (0 : ℝ →ₗ[ℝ] ℝ →ₗ[ℝ] ℝ) 2
    (∑ i ∈ ({1, 2} : Finset ℕ), (i : ℝ)) := by
  refine IsEquilibriumStrategy.sum ioi_add ioi_mass zero_adv ⊤ zero_unbeatable le_rfl
    ⟨1, by simp⟩ fun i hi ↦ ?_
  refine (isEquilibriumStrategy_iff ioi_add ioi_mass zero_adv ⊤ zero_unbeatable le_rfl _).mpr
    ⟨?_, Submodule.mem_top⟩
  simp only [Finset.mem_insert, Finset.mem_singleton] at hi
  rcases hi with rfl | rfl <;> norm_num

/-- The pooled population of the players other than `0` in the profile `(1, 2, 4)`. -/
example : others (![1, 2, 4] : Fin 3 → ℝ) 0 = 6 := by
  simp [others, Finset.sum_erase_eq_sub, Fin.sum_univ_three]
  norm_num

/-- A player's deviation does not change the pooled population of the others. -/
example (σ : Fin 3 → ℝ) (x : ℝ) : others (Function.update σ 1 x) 1 = others σ 1 :=
  others_update σ 1 x

end MathlibExtTest.GameTheory.PopulationContest
