/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import CSLibExt.Computability.Decidability.LanguageDiagonalCompletions

/-! # Tests on finite traces of binary languages -/

namespace CSLibExtTest.LanguageDiagonalCompletions

open BinaryLanguageDiagonal

-- Fix every answer up to length one, including acceptance of the empty word and of [true],
-- but rejection of [false]. Neither side of the completed language admits a recognizer.
example : ∃ L : Set (List Bool), [] ∈ L ∧ [true] ∈ L ∧ [false] ∉ L ∧
    ¬ REPred (· ∈ L) ∧ ¬ REPred (· ∉ L) := by
  let P : Set (List Bool) := {w | false ∉ w}
  have h := continuum_completions 1 P
  obtain ⟨⟨L, hp, hL⟩⟩ := Cardinal.mk_ne_zero_iff.mp (h.trans_ne Cardinal.continuum_ne_zero)
  refine ⟨L, (hp [] (by decide)).mpr (by simp [P]),
    (hp [true] (by decide)).mpr (by simp [P]), ?_, hL⟩
  exact fun hx => (by simp [P] : [false] ∉ P) ((hp [false] (by decide)).mp hx)

-- Bounded answers need not be realizable by the empty or universal language. The family
-- of completions remains uncountable even when all short words are forbidden.
example (b : ℕ) : ¬ Countable {L : Set (List Bool) //
    (∀ w : List Bool, w.length ≤ b → (w ∈ L ↔ w ∈ (∅ : Set (List Bool)))) ∧
    ¬ REPred (· ∈ L) ∧ ¬ REPred (· ∉ L)} := by
  rw [← Cardinal.mk_le_aleph0_iff, continuum_completions]
  exact Cardinal.aleph0_lt_continuum.not_ge

end CSLibExtTest.LanguageDiagonalCompletions
