/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import CSLibExt.Logics.FirstOrder.ChurchUndecidability

/-!
# Tests for Church's theorem

The codes of the valid arithmetic sentences do not form a computable set, and neither does their
complement.
-/

open FirstOrder FirstOrder.Language Cslib.Logic.FOL Cslib.Logic.ChurchWanted

namespace CSLibExtTest.Logics.FirstOrder.ChurchUndecidability

example : ¬ ComputablePred (fun n : ℕ => ∃ φ : ArithmeticLanguage.Sentence,
    codeSentence φ = n ∧ ∀ (M : Type) [ArithmeticLanguage.Structure M], (M ⊨ φ)) :=
  church_fol_validity_undecidable

example : ¬ ComputablePred (fun n : ℕ => ¬ ∃ φ : ArithmeticLanguage.Sentence,
    codeSentence φ = n ∧ ∀ (M : Type) [ArithmeticLanguage.Structure M], (M ⊨ φ)) := by
  intro h
  apply church_fol_validity_undecidable
  simpa using h.not

end CSLibExtTest.Logics.FirstOrder.ChurchUndecidability
