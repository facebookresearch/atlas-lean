/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.GameTheory.IntersectionGames
import Mathlib.Tactic

/-!
# Tests for the dual game and the games of the coalitions meeting a set

* A two-player game `v` with `v({0}) = 1`, `v({1}) = 2` and `v({0, 1}) = 5` has the dual worths
  `v*({0}) = 3`, `v*({1}) = 4` and `v*({0, 1}) = 5`, and the dual of the dual is `v`.
* On three players, `g_{0,1}` gives worth `0` to `{2}` and `1` to `{1, 2}`; Shapley's formula pays
  `(1/2, 1/2, 0)` in `g_{0,1}` and `1/3` to everyone in `g_X`.
* The dual of the unanimity game of `{0}` is `g_{0}`.
* The three games `g_{0}`, `g_{1}` and `g_{0,1}` on two players are linearly independent.
-/

open MathlibExt.GameTheory.ShapleyValue

namespace MathlibExtTest.GameTheory.IntersectionGames

open Classical in
-- `v(∅) = 0`, `v({0}) = 1`, `v({1}) = 2`, `v({0, 1}) = 5`.
private noncomputable def v₂ : CoopGame (Fin 2) :=
  ⟨fun S => if S = Set.univ then 5 else if S = {0} then 1 else if S = {1} then 2 else 0, by
    have h0 : (∅ : Set (Fin 2)) ≠ Set.univ := Set.empty_ne_univ
    have h1 : (∅ : Set (Fin 2)) ≠ {0} := (Set.singleton_nonempty 0).ne_empty.symm
    have h2 : (∅ : Set (Fin 2)) ≠ {1} := (Set.singleton_nonempty 1).ne_empty.symm
    simp [h0, h1, h2]⟩

private theorem compl_zero : ({0} : Set (Fin 2))ᶜ = {1} := by
  ext x
  fin_cases x <;> simp

private theorem compl_one : ({1} : Set (Fin 2))ᶜ = {0} := by
  ext x
  fin_cases x <;> simp

/-- The dual worths of the two-player game: `v*({0}) = 5 - v({1}) = 3`. -/
example : (dualGame v₂).charFun {0} = 3 := by
  rw [dualGame_charFun, compl_zero]
  have h : ({1} : Set (Fin 2)) ≠ {0} := by
    intro h
    have : (1 : Fin 2) ∈ ({0} : Set (Fin 2)) := h ▸ rfl
    simp at this
  simp [v₂, h]
  norm_num

/-- `v*({1}) = 5 - v({0}) = 4`. -/
example : (dualGame v₂).charFun {1} = 4 := by
  rw [dualGame_charFun, compl_one]
  simp [v₂]
  norm_num

/-- `v*({0, 1}) = 5 - v(∅) = 5`. -/
example : (dualGame v₂).charFun Set.univ = 5 := by
  rw [dualGame_charFun, Set.compl_univ, v₂.empty]
  simp [v₂]

/-- The dual of the dual is the game itself. -/
example : dualGame (dualGame v₂) = v₂ := dualGame_dualGame v₂

/-- `g_{0,1}` on three players gives worth `0` to `{2}` and `1` to `{1, 2}`. -/
example : (intersectionGame ({0, 1} : Finset (Fin 3))).charFun {2} = 0 ∧
    (intersectionGame ({0, 1} : Finset (Fin 3))).charFun {1, 2} = 1 := by
  classical
  constructor
  · rw [intersectionGame_charFun, ite_eq_right_iff]
    rintro ⟨x, hx, hx2⟩
    simp only [Finset.coe_insert, Finset.coe_singleton, Set.mem_insert_iff,
      Set.mem_singleton_iff] at hx hx2
    subst hx2
    rcases hx with h | h <;> exact absurd h (by decide)
  · rw [intersectionGame_charFun, ite_eq_left_iff]
    exact fun h => absurd ⟨1, by simp, by simp⟩ h

/-- Shapley's formula pays `(1/2, 1/2, 0)` in `g_{0,1}` on three players. -/
example : shapleyFormula (intersectionGame ({0, 1} : Finset (Fin 3))) 0 = 1 / 2 ∧
    shapleyFormula (intersectionGame ({0, 1} : Finset (Fin 3))) 1 = 1 / 2 ∧
    shapleyFormula (intersectionGame ({0, 1} : Finset (Fin 3))) 2 = 0 := by
  have hne : ({0, 1} : Finset (Fin 3)).Nonempty := ⟨0, by simp⟩
  rw [shapleyFormula_intersectionGame hne, shapleyFormula_intersectionGame hne,
    shapleyFormula_intersectionGame hne]
  norm_num

/-- In `g_X`, every one of three players gets `1/3`. -/
example (i : Fin 3) :
    shapleyFormula (intersectionGame (Finset.univ : Finset (Fin 3))) i = 1 / 3 := by
  simp only [shapleyFormula_intersectionGame Finset.univ_nonempty, Finset.mem_univ, ↓reduceIte,
    Finset.card_univ, Fintype.card_fin]
  norm_num

/-- The dual of the unanimity game of `{0}` is the game of the coalitions meeting `{0}`. -/
example : dualGame (unanimity ({0} : Finset (Fin 3))) = intersectionGame {0} :=
  dualGame_unanimity (Finset.singleton_nonempty 0)

/-- On two players, `g_{0}`, `g_{1}` and `g_{0,1}` are linearly independent. -/
example : LinearIndependent ℝ
    (fun T : {T : Finset (Fin 2) // T ≠ ∅} => intersectionGame (T : Finset (Fin 2))) :=
  linearIndependent_intersectionGame

/-- On all games of three players, Shapley's formula is additive, Pareto efficient and group
proportional. -/
example : IsAdditiveValue (L := ⊤) (fun v => shapleyFormula (v : CoopGame (Fin 3))) ∧
    IsParetoEfficient (L := ⊤) (fun v => shapleyFormula (v : CoopGame (Fin 3))) ∧
    IsGroupProportional (L := ⊤) (fun v => shapleyFormula (v : CoopGame (Fin 3))) := by
  refine ⟨fun v w => ?_, fun v => shapleyFormula_isEfficient (v : CoopGame (Fin 3)),
    fun T hT a h i => ?_⟩
  · simp [Submodule.coe_add, map_add]
  · simp only [map_smul, Pi.smul_apply, smul_eq_mul, shapleyFormula_intersectionGame hT]
    split_ifs <;> ring

/-- The zero map on all games of two players is additive but neither Pareto efficient nor group
proportional: `g_{0}` has worth `1` and should pay `1` to player `0`. -/
example : IsAdditiveValue (L := ⊤) (fun _ => (0 : Fin 2 → ℝ)) ∧
    ¬ IsParetoEfficient (L := ⊤) (fun _ => (0 : Fin 2 → ℝ)) ∧
    ¬ IsGroupProportional (L := ⊤) (fun _ => (0 : Fin 2 → ℝ)) := by
  refine ⟨fun v w => by simp, fun h => ?_, fun h => ?_⟩
  · have := h ⟨intersectionGame {0}, Submodule.mem_top⟩
    rw [intersectionGame_charFun] at this
    simp at this
  · have := h {0} (Finset.singleton_nonempty 0) 1 Submodule.mem_top 0
    simp at this

end MathlibExtTest.GameTheory.IntersectionGames
