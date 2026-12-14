/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import CSLibExt.Logics.FirstOrder.TarskiUndefinability

/-!
# Tests for Tarski's undefinability of truth

No arithmetic formula with one free variable defines truth in `ℕ` for the Gödel numbering
`codeSentence`: not the formula `x = x`, not any formula at all, and no formula defines falsity
either, since its negation would define truth.
-/

open FirstOrder FirstOrder.Language Cslib.Logic.FOL Cslib.Logic.TarskiWanted
open Cslib.Logic.ChurchWanted (codeSentence)

namespace CSLibExtTest.Logics.FirstOrder.TarskiUndefinability

example : ¬ ∃ τ : ArithmeticLanguage.BoundedFormula Empty 1, ∀ σ : ArithmeticLanguage.Sentence,
    ((ℕ ⊨ instantiate (Arithmetic.numeral (codeSentence σ)) τ) ↔ (ℕ ⊨ σ)) :=
  fun ⟨τ, hτ⟩ => tarski_undefinability_of_truth τ hτ

example : ¬ ∀ σ : ArithmeticLanguage.Sentence,
    ((ℕ ⊨ instantiate (Arithmetic.numeral (codeSentence σ))
      (BoundedFormula.equal (Term.var (Sum.inr 0)) (Term.var (Sum.inr 0)))) ↔ (ℕ ⊨ σ)) :=
  tarski_undefinability_of_truth _

example : ¬ ∃ τ : ArithmeticLanguage.BoundedFormula Empty 1, ∀ σ : ArithmeticLanguage.Sentence,
    ((ℕ ⊨ instantiate (Arithmetic.numeral (codeSentence σ)) τ) ↔ ¬ (ℕ ⊨ σ)) := by
  rintro ⟨τ, hτ⟩
  apply tarski_undefinability_of_truth τ.not
  intro σ
  have h : instantiate (Arithmetic.numeral (codeSentence σ)) τ.not =
      (instantiate (Arithmetic.numeral (codeSentence σ)) τ).not := by
    simp [BoundedFormula.not, instantiate_bot]
  rw [h, Sentence.realize_not, hτ σ, not_not]

end CSLibExtTest.Logics.FirstOrder.TarskiUndefinability
