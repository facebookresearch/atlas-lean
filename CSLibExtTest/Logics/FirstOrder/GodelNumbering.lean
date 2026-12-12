/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import CSLibExt.Logics.FirstOrder.GodelNumbering

namespace GodelNumberingTest

open FirstOrder FirstOrder.Language Cslib.Logic.FOL Cslib.Logic.ChurchWanted

/-- The sentence numbering is the formula numbering with no bound variables. -/
example (φ : ArithmeticLanguage.Sentence) : codeSentence φ = codeFormula φ :=
  rfl

/-- Falsity has code `0`. -/
example : codeFormula (.falsum : ArithmeticLanguage.BoundedFormula Empty 0) = 0 :=
  rfl

/-- An implication is coded by tag `2` and the pair of the codes of its parts. -/
example (φ ψ : ArithmeticLanguage.BoundedFormula Empty 0) :
    codeFormula (.imp φ ψ) = Nat.pair 2 (Nat.pair (codeFormula φ) (codeFormula ψ)) :=
  rfl

end GodelNumberingTest
