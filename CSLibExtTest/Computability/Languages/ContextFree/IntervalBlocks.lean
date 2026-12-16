/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import CSLibExt.Computability.Languages.ContextFree.IntervalBlocks

/-! # Boundary and order tests for the interval-block grammar -/

open Cslib.Language

namespace CSLibExtTest.IntervalBlocks

private abbrev word (n m : ℕ) := List.replicate n false ++ List.replicate m true

private theorem accepts_iff (n m : ℕ) : word n m ∈ intervalBlockGrammar.language ↔
    2 * m ≤ n ∧ n < 3 * m := by
  rw [intervalBlockGrammar_language, mem_intervalBlockLanguage_iff]

example : [] ∉ intervalBlockGrammar.language :=
  fun h => (by decide : ¬(2 * 0 ≤ 0 ∧ 0 < 3 * 0)) ((accepts_iff 0 0).mp h)

example : word 5 3 ∉ intervalBlockGrammar.language ∧ word 6 3 ∈ intervalBlockGrammar.language ∧
    word 7 3 ∈ intervalBlockGrammar.language ∧ word 8 3 ∈ intervalBlockGrammar.language ∧
    word 9 3 ∉ intervalBlockGrammar.language := by
  simp only [accepts_iff]
  decide

-- Correct multiplicities alone do not suffice: 010 is out of order.
example : [false, true, false] ∉ intervalBlockGrammar.language := by
  rw [intervalBlockGrammar_language]
  rintro ⟨n, m, -, -, he⟩
  obtain rfl : 2 = n := by
    simpa [List.count_append, List.count_replicate] using congrArg (List.count false) he
  obtain rfl : 1 = m := by
    simpa [List.count_append, List.count_replicate] using congrArg (List.count true) he
  contradiction

example {w rs ss} (hr : LeftDerivation intervalBlockGrammar [.nonterminal false] w rs)
    (hs : LeftDerivation intervalBlockGrammar [.nonterminal false] w ss) : rs = ss := by
  by_contra hne
  exact intervalBlockGrammar_not_isAmbiguous ⟨w, rs, ss, hne, hr, hs⟩

example : intervalBlockGrammar.language.IsContextFree ∧ ¬intervalBlockGrammar.language.IsRegular := by
  rw [intervalBlockGrammar_language]
  exact ⟨intervalBlockLanguage_isContextFree, intervalBlockLanguage_not_isRegular⟩

end CSLibExtTest.IntervalBlocks
