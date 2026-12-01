/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import CSLibExt.Logics.Propositional.NMatrix

/-! # Tests for nondeterministic logical matrices -/

namespace Cslib.Logic.NMatrix

private inductive Symbol : ℕ → Type
  | top : Symbol 0
  | loose : Symbol 1
  | agree : Symbol 2

private def matrix : NMatrix Symbol Bool where
  values_nonempty := ⟨false⟩
  designated := {true}
  outputs := fun s xs => match s with
    | .top => {true}
    | .loose => Set.univ
    | .agree => {xs 0 == xs 1}
  outputs_nonempty := by
    intro n s xs
    cases s with
    | top => exact ⟨true, rfl⟩
    | loose => exact ⟨true, trivial⟩
    | agree => exact ⟨xs 0 == xs 1, rfl⟩

private abbrev F := Formula Symbol ℕ

private def looseFormula : F := .func Symbol.loose fun _ => .var 0
private def repeatFormula : F := .func Symbol.agree fun _ => looseFormula
private def topFormula : F := .func Symbol.top Fin.elim0

-- Each occurrence of `looseFormula` may be assigned either value, but not independently.
example : matrix.Entails ∅ repeatFormula := by
  intro f hf _
  have h := hf Symbol.agree (fun _ => looseFormula)
  simpa [matrix, repeatFormula] using h

-- Nullary connectives have an empty argument tuple, not a variable argument.
example : matrix.Entails ∅ topFormula := by
  intro f hf _
  exact hf Symbol.top Fin.elim0

example : matrix.HasTheorem ℕ := ⟨repeatFormula, by
  intro f hf _
  simpa [matrix, repeatFormula] using hf Symbol.agree (fun _ => looseFormula)⟩

example (x : ℕ → Bool) : ∃ f : F → Bool, matrix.IsValuation f ∧ ∀ i, f (.var i) = x i :=
  matrix.exists_valuation x

example : ¬ matrix.Entails ∅ (.var 0 : F) := by
  intro h
  obtain ⟨f, hf, hv⟩ := matrix.exists_valuation (fun _ : ℕ => false)
  have hn := h f hf (by simp)
  rw [hv] at hn
  exact Bool.noConfusion (Set.mem_singleton_iff.mp hn)

example : ¬ matrix.Deterministic := by
  intro h
  obtain ⟨b, hb⟩ := h Symbol.loose (fun _ => false)
  have h₁ : true ∈ ({b} : Set Bool) := by rw [← hb]; trivial
  have h₂ : false ∈ ({b} : Set Bool) := by rw [← hb]; trivial
  exact Bool.noConfusion ((Set.mem_singleton_iff.mp h₁).trans (Set.mem_singleton_iff.mp h₂).symm)

end Cslib.Logic.NMatrix
