/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import CSLibExt.Computability.Languages.SubstringRightLinearTrace

/-! # Completed and incomplete traces of the nine-rule grammar -/

namespace CSLibExtTest.SubstringRightLinearTrace

open SubstringTrace

example : grammar.rules.card = 9 := by decide

-- This prefix ends in 10 without a match. Its residual nonterminal is state two, not a word
-- the grammar may already emit by erasing its state.
example : let w := [true,true,false]
    grammar.Derives [Symbol.nonterminal (0 : Fin 4)]
      (w.map Symbol.terminal ++ [Symbol.nonterminal (2 : Fin 4)]) ∧ w ∉ grammar.language := by
  constructor
  · apply (reachable_iff _).mpr
    exact Or.inl ⟨[true,true,false],rfl⟩
  · rw [language_exact.1, language_exact.2]
    change ¬ ([true,false,true] <:+: [true,true,false])
    decide

-- The absorbing state permits arbitrary suffix bits after the first match, even 00.
example : [true,false,true,false,false] ∈ grammar.language := by
  rw [language_exact.1, language_exact.2]
  change [true,false,true] <:+: [true,false,true,false,false]
  decide

-- Two occurrences of 11 separated by zeros are not sufficient, unlike an optional-gap NFA.
example : [true,true,false,false,true,true] ∉ grammar.language := by
  rw [language_exact.1, language_exact.2]
  change ¬ ([true,false,true] <:+: [true,true,false,false,true,true])
  decide

end CSLibExtTest.SubstringRightLinearTrace
