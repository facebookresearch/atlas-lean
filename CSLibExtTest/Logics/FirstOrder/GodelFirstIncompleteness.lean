/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import CSLibExt.Logics.FirstOrder.GodelFirstIncompleteness

/-!
# Gödel incompleteness in the standard model

The standard model supplies the consistency hypothesis. Applying the theorem thus gives an
unconditionally true, independent sentence; the other example checks an actual PA axiom.
-/

open FirstOrder FirstOrder.Language Cslib.Logic.FOL Cslib.Logic.GodelFirstWanted

private theorem consistent : PAConsistent := by
  rintro ⟨Γ, hΓ, hd⟩
  let v : ℕ → ℕ := id
  have hh := hd.sound v (by
    intro ψ hp
    obtain ⟨τ, ht, rfl⟩ := hΓ ψ hp
    rw [Formula.realize_relabel, Subsingleton.elim (v ∘ Empty.elim) (fun e : Empty ↦ e.elim)]
    exact (Arithmetic.sentence_realize_iff τ).mp (Arithmetic.nat_models_PA τ ht))
  exact Formula.realize_bot.mp hh

example : PAProvable Arithmetic.qAxiomOne := by
  apply Provable.of_mem
  exact ⟨Arithmetic.qAxiomOne, Or.inl (by simp [Arithmetic.QTheory]), rfl⟩

example : ∃ σ : ArithmeticLanguage.Sentence, (ℕ ⊨ σ) ∧ ¬ PAProvable σ ∧ ¬ PAProvable σ.not :=
  godel_first_incompleteness consistent
