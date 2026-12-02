/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.GroupTheory.DiophantineAbelianPredicates

/-! # Tests for joint satisfiability of group equations and abelianization constraints -/

open MathlibExt.GroupTheory.DiophantineAbelianPredicates

private def variableWord : List ((Fin 1 ⊕ ℕ) × Bool) := [(.inr 0, true)]

private def constraintWord : List ((Fin 1 ⊕ ℕ) × Bool) :=
  [(.inr 0, true), (.inl 0, false)]

/-- The equation `X = 1` is satisfiable by itself. -/
example {A : Type*} [CommGroup A] (g : A) :
    Satisfiable (fun _ : Fin 1 ↦ g) [variableWord] [] := by
  exact ⟨fun _ ↦ 1, by simp [variableWord]⟩

/-- The constraint `ab(X) = ab(g)` is satisfiable by itself. -/
example {A : Type*} [CommGroup A] (g : A) :
    Satisfiable (fun _ : Fin 1 ↦ g) [] [constraintWord] := by
  exact ⟨fun _ ↦ g, by simp [constraintWord]⟩

/-- The two systems cannot be solved with a single assignment when `g ≠ 1`. -/
example {A : Type*} [CommGroup A] (g : A) (hg : g ≠ 1) :
    ¬ Satisfiable (fun _ : Fin 1 ↦ g) [variableWord] [constraintWord] := by
  rintro ⟨x, hx, hconstraint⟩
  have hx0 : x 0 = 1 := by
    simpa [variableWord] using hx variableWord (by simp)
  have h : Group.Abelianization.of (g⁻¹) = 1 := by
    simpa [constraintWord, hx0] using hconstraint constraintWord (by simp)
  have h' : g⁻¹ = 1 := by
    simpa using congrArg (Group.Abelianization.lift (MonoidHom.id A)) h
  exact hg (inv_eq_one.mp h')

private def commutatorWord : List ((Fin 2 ⊕ ℕ) × Bool) :=
  [(.inl 0, true), (.inl 1, true), (.inl 0, false), (.inl 1, false)]

/-- A commutator of constant words is a valid constraint in the abelianization. -/
example : Satisfiable (FreeGroup.of : Fin 2 → FreeGroup (Fin 2)) [] [commutatorWord] := by
  exact ⟨fun _ ↦ 1, by simp [commutatorWord]⟩
