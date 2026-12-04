/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.GameTheory.MechanismDesign.FiniteSynthesis.Menus
import Mathlib.Tactic.NormNum

/-! # Tests for finite menus -/

open MathlibExt.GameTheory.MechanismDesign.FiniteSynthesis

namespace MathlibExtTest.GameTheory.MechanismDesign.FiniteSynthesis.Menus

example (τ : Fin 5 → Fin 7) : (menu τ).card ≤ 5 := by
  simpa using card_menu_le τ

example (τ : Fin 5 → Fin 7) (out : Fin 7) : (menuWithOutside τ out).card ≤ 6 := by
  simpa using card_menuWithOutside_le τ out

/-- An outside option already on the menu adds nothing. -/
example : menuWithOutside (fun t : Fin 2 ↦ if t = 0 then (0 : Fin 3) else 1) 0 =
    menu (fun t : Fin 2 ↦ if t = 0 then (0 : Fin 3) else 1) :=
  menuWithOutside_eq_of_mem (mem_menu_self _ 0)

/-- Eight item vectors on three items: the menu has eight entries. -/
example : (menu (id : (Fin 3 → Bool) → (Fin 3 → Bool))).card = 8 :=
  (card_menu_indicator 3).2

/-- Swapping the bundles is not truthful, so it is not a choice from its own menu. -/
example : ¬ IsChoice (fun (t : Fin 2) (e : Fin 2) ↦ if e = t then (1 : ℝ) else 0)
    (menu fun t : Fin 2 ↦ if t = 0 then (1 : Fin 2) else 0)
    (fun t : Fin 2 ↦ if t = 0 then (1 : Fin 2) else 0) := by
  rw [isChoice_menu_iff]
  intro h
  have := h 0 1
  norm_num at this

/-- A constant table is truthful, and its menu has one entry. -/
example : IsTruthful (fun (t : Fin 2) (e : Fin 3) ↦ (t : ℝ) * e) (fun _ ↦ 2) ∧
    (menu (fun _ : Fin 2 ↦ (2 : Fin 3))).card = 1 :=
  ⟨fun _ _ ↦ le_rfl, by simp [menu, Finset.image_const Finset.univ_nonempty]⟩

end MathlibExtTest.GameTheory.MechanismDesign.FiniteSynthesis.Menus
