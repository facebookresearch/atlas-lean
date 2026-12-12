/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.ModelTheory.PoonenUniversalExistentialDefinition
import Mathlib.Data.Rat.Lemmas

/-!
# Tests for Poonen's universal-existential definition of the integers in the rationals
-/

set_option autoImplicit false

@[expose] public section

namespace PoonenUniversalExistentialDefinitionTest

open MvPolynomial MathlibExt.ModelTheory.DefiningIntegersInRationalsWanted

/-- The theorem with the wanted statement's binders. -/
example : ∃ P : MvPolynomial (Fin 1 ⊕ Fin 2 ⊕ Fin 7) ℤ, ∀ t : ℚ,
    t ∈ Set.range ((↑) : ℤ → ℚ) ↔
      ∀ a : Fin 2 → ℚ, ∃ x : Fin 7 → ℚ,
        eval₂ (Int.castRingHom ℚ) (Sum.elim (fun _ => t) (Sum.elim a x)) P = 0 :=
  exists_forall_two_exists_seven_poonen

/-- For Poonen's polynomial, the integer `-5` satisfies the formula and `1 / 2` does not: some
`a₁, a₂` admit no `x₁, …, x₇`. -/
example : ∃ P : MvPolynomial (Fin 1 ⊕ Fin 2 ⊕ Fin 7) ℤ,
    (∀ a : Fin 2 → ℚ, ∃ x : Fin 7 → ℚ,
      eval₂ (Int.castRingHom ℚ) (Sum.elim (fun _ => (-5 : ℚ)) (Sum.elim a x)) P = 0) ∧
    ∃ a : Fin 2 → ℚ, ∀ x : Fin 7 → ℚ,
      eval₂ (Int.castRingHom ℚ) (Sum.elim (fun _ => (1 / 2 : ℚ)) (Sum.elim a x)) P ≠ 0 := by
  obtain ⟨P, hP⟩ := exists_forall_two_exists_seven_poonen
  refine ⟨P, (hP (-5)).1 ⟨-5, by norm_num⟩, ?_⟩
  by_contra h
  push Not at h
  obtain ⟨n, hn⟩ := (hP (1 / 2)).2 h
  have := congrArg Rat.den hn
  simp [one_div] at this

/-- Poonen's explicit formula holds at the integer `3` for every `a, b`. -/
example := (mem_range_intCast_iff_forall_exists_poonen 3).1 ⟨3, by norm_num⟩

/-- Poonen's explicit formula fails at `1 / 2` for some `a, b`. -/
example := mt (mem_range_intCast_iff_forall_exists_poonen (1 / 2)).2 (by
  rintro ⟨n, hn⟩
  have := congrArg Rat.den hn
  simp [one_div] at this)

end PoonenUniversalExistentialDefinitionTest
