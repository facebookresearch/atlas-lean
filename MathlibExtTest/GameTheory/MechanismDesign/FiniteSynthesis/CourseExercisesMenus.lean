/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.GameTheory.MechanismDesign.FiniteSynthesis.Menus
public import Mathlib.Data.Fintype.Pi
public import Mathlib.Tactic.NormNum

/-!
# Course exercises: menus (week 13)

A genuinely additive example: one buyer with additive `0/1` values on `n` items, sold each item
separately at price `1/2`. The truthful table offers `2 ^ n` distinct menu entries, one for each
type, so the bound `|menu| ≤ |T|` is attained and is exponential in the number of items. Also the
duplicate-row count of Exercise 13.3(a).
-/

@[expose] public section

namespace MathlibExtTest.GameTheory.MechanismDesign.FiniteSynthesis.CourseExercisesMenus

open MathlibExt.GameTheory.MechanismDesign.FiniteSynthesis Finset

/-- Additive value of the bundle `e.1` to type `t` (number of wanted items received) minus the
price `e.2`. -/
noncomputable def additiveUtility (n : ℕ) (t : Fin n → Bool) (e : (Fin n → Bool) × ℝ) : ℝ :=
  (∑ j, if t j = true ∧ e.1 j = true then (1 : ℝ) else 0) - e.2

/-- Selling every item separately at price `1/2`: type `t` buys exactly its wanted items. -/
noncomputable def separateSale (n : ℕ) (t : Fin n → Bool) : (Fin n → Bool) × ℝ :=
  (t, ∑ j, if t j = true then (1 / 2 : ℝ) else 0)

/-- **Exercise 13.4 (additive, truthful).** Separate sale is truthful for additive buyers. -/
theorem separateSale_truthful (n : ℕ) : IsTruthful (additiveUtility n) (separateSale n) := by
  intro t s
  simp only [additiveUtility, separateSale, ← Finset.sum_sub_distrib]
  apply Finset.sum_le_sum
  intro j _
  rcases Bool.eq_false_or_eq_true (t j) with h | h <;>
    rcases Bool.eq_false_or_eq_true (s j) with h' | h' <;> norm_num [h, h']

/-- **Exercise 13.4 (additive, exponential menu).** The menu has exactly `2 ^ n` entries. -/
theorem separateSale_card_menu (n : ℕ) : (menu (separateSale n)).card = 2 ^ n := by
  classical
  rw [menu, Finset.card_image_of_injective _ (fun a b h => congrArg Prod.fst h)]
  simp

/-- **Exercise 13.4 (additive, participation).** Every type weakly prefers its entry to the
empty bundle at price `0`. -/
theorem separateSale_ir (n : ℕ) :
    IsIR (additiveUtility n) (fun _ => false, 0) (separateSale n) := by
  intro t
  have h : ((fun _ => false, (0 : ℝ)) : (Fin n → Bool) × ℝ) = separateSale n (fun _ => false) := by
    simp [separateSale]
  rw [h]
  exact separateSale_truthful n t _

/-- **Exercise 13.3(a).** Three types with rows `(0,0)`, `(1,3)`, `(1,3)`: the menu has two
entries, so `|menu| ≤ |T|` is not tight. -/
theorem ex13_3a_duplicate_rows :
    (menu (fun t : Fin 3 ↦ if t = 0 then ((0 : ℚ), (0 : ℚ)) else (1, 3))).card = 2 := by
  decide

end MathlibExtTest.GameTheory.MechanismDesign.FiniteSynthesis.CourseExercisesMenus
