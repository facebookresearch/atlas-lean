/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import CSLibExt.Logics.FirstOrder.DiophantineDefinability

/-!
# Tests for the arithmetic definability of Diophantine sets

The sentence `∃ x, x = 5 ∧ x = x` holds in `ℕ`, while `∃ x, x = 5 ∧ x = 0` fails; the code of
`∃ x, x = m ∧ φ(x)` is primitive recursive in `m`; distinct sentences have distinct Gödel numbers.
-/

open FirstOrder FirstOrder.Language Cslib.Logic.FOL Cslib.Logic.FOL.Arithmetic

namespace CSLibExtTest.Logics.FirstOrder.DiophantineDefinability

/-- The formula `x = x` in one bound variable. -/
def selfEq : ArithmeticLanguage.BoundedFormula Empty 1 :=
  BoundedFormula.equal (Term.var (Sum.inr 0)) (Term.var (Sum.inr 0))

/-- The formula `x = 0` in one bound variable. -/
def isZero : ArithmeticLanguage.BoundedFormula Empty 1 :=
  BoundedFormula.equal (Term.var (Sum.inr 0)) zeroTermBound

example : ℕ ⊨ existsEq selfEq 5 := by
  rw [realize_existsEq]
  rfl

example : ¬ ℕ ⊨ existsEq isZero 5 := by
  rw [realize_existsEq, realize_numeral]
  intro h
  change (5 : ℕ) = 0 at h
  omega

example : Primrec fun m => existsCode (Cslib.Logic.ChurchWanted.codeFormula selfEq) m :=
  primrec_existsCode.comp (Primrec.const _) Primrec.id

example : Cslib.Logic.ChurchWanted.codeSentence (existsEq selfEq 5) ≠
    Cslib.Logic.ChurchWanted.codeSentence (existsEq isZero 5) := by
  intro h
  have h' := Cslib.Logic.ChurchWanted.codeSentence_injective h
  simp [existsEq, selfEq, isZero, zeroTermBound] at h'

end CSLibExtTest.Logics.FirstOrder.DiophantineDefinability
