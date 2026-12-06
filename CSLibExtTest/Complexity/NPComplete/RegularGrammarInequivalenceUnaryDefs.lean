/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import CSLibExt.Complexity.NPComplete.RegularGrammarInequivalenceUnaryDefs

namespace MetaMathlibExt.Complexity.NPComplete.RegularGrammarInequivalenceUnary

open MetaMathlibExt.BitstringEncoding (bitDecode bitDecode_bitEncode bitEncode)
open MetaMathlibExt.Complexity.NPComplete.ReynoldsCovering

/-- The decision problem accepts an encoded instance exactly when it is well formed and feasible. -/
private theorem dec_bitEncode (i : ReynoldsCoveringInstance) :
    regularGrammarInequivalenceUnaryDec (bitEncode i) = true ↔
      WellFormed i ∧ RegularGrammarInequivalenceFeasible i := by
  simp [regularGrammarInequivalenceUnaryDec, bitDecode_bitEncode]

/-- The grammar `S → 0`, with one nonterminal. -/
private abbrev g0 : GrammarData := (1, 0, [(0, [(true, 0)])])

/-- The grammar with one nonterminal and no productions. -/
private abbrev gEmpty : GrammarData := (1, 0, [])

/-- `S → 0` generates the word `0`. -/
private theorem g0_mem : [0] ∈ (toEncodedCFG g0).language :=
  Cslib.Language.EncodedCFG.mem_language_iff.2 (ContextFreeGrammar.Produces.single
    ⟨_, Cslib.Language.EncodedCFG.mem_toCFG_rules.2 ⟨_, List.mem_singleton_self _, rfl⟩,
      ContextFreeRule.Rewrites.input_output⟩)

/-- A grammar without productions derives nothing from its start symbol, so it generates no
word. -/
private theorem gEmpty_not_mem (x : List ℕ) : x ∉ (toEncodedCFG gEmpty).language := by
  intro h
  rw [Cslib.Language.EncodedCFG.mem_language_iff] at h
  rcases Relation.ReflTransGen.cases_head h with h | ⟨_, ⟨r, hr, _⟩, _⟩
  · cases x with
    | nil => simp at h
    | cons _ _ => simp at h
  · simp [toEncodedCFG] at hr

/-- `S → 0` and the grammar without productions generate different languages: only the first
contains `0`. -/
private theorem g0_ne_gEmpty : (toEncodedCFG g0).language ≠ (toEncodedCFG gEmpty).language :=
  fun h => gEmpty_not_mem [0] (h ▸ g0_mem)

/-- Both grammars are regular (`S → 0` has the form `A → a`). -/
private theorem g0_regular : IsRegularGrammar g0 ∧ IsRegularGrammar gEmpty := by
  simp [IsRegularGrammar, isRegularRhs]

/-- The decision problem accepts `S → 0` against the grammar without productions. -/
example : regularGrammarInequivalenceUnaryDec
    (bitEncode ((1, g0, gEmpty) : ReynoldsCoveringInstance)) = true :=
  (dec_bitEncode _).2 ⟨⟨by simp only [GrammarWellFormed]; decide,
    by simp only [GrammarWellFormed]; decide, g0_regular.1, g0_regular.2, rfl⟩, g0_ne_gEmpty⟩

/-- It rejects `S → 0` against itself: equal grammars generate equal languages. -/
example : WellFormed ((1, g0, g0) : ReynoldsCoveringInstance) ∧
    regularGrammarInequivalenceUnaryDec (bitEncode ((1, g0, g0) : ReynoldsCoveringInstance)) =
      false := by
  refine ⟨⟨by simp only [GrammarWellFormed]; decide, by simp only [GrammarWellFormed]; decide,
    g0_regular.1, g0_regular.1, rfl⟩, ?_⟩
  cases hd : regularGrammarInequivalenceUnaryDec
      (bitEncode ((1, g0, g0) : ReynoldsCoveringInstance))
  · rfl
  · exact absurd ((dec_bitEncode _).1 hd).2 (fun h => h rfl)

/-- The regular forms are `a` and `a B`: `0 0` and `B` alone are not. -/
example : isRegularRhs [(true, 0)] = true ∧ isRegularRhs [(true, 0), (false, 1)] = true ∧
    isRegularRhs [(true, 0), (true, 0)] = false ∧ isRegularRhs [(false, 1)] = false := by
  decide

/-- Malformed: a two-letter alphabet. The languages still differ, so the feasibility predicate
alone accepts the instance; `WellFormed` requires one letter. -/
example : RegularGrammarInequivalenceFeasible ((2, g0, gEmpty) : ReynoldsCoveringInstance) ∧
    ¬ WellFormed ((2, g0, gEmpty) : ReynoldsCoveringInstance) :=
  ⟨g0_ne_gEmpty, fun h => absurd h.2.2.2.2 (by decide)⟩

/-- Malformed: the grammar `S → 0 0`, which is not in regular form. -/
example : ¬ WellFormed ((1, (1, 0, [(0, [(true, 0), (true, 0)])]), gEmpty) :
    ReynoldsCoveringInstance) := fun h => by
  have := h.2.2.1 _ (List.mem_singleton_self _)
  simp [isRegularRhs] at this

/-- A lone continuation bit is a truncated instance encoding. -/
example : regularGrammarInequivalenceUnaryDec [true] = false := by
  have h : bitDecode (α := ReynoldsCoveringInstance) [true] = none := rfl
  simp [regularGrammarInequivalenceUnaryDec, h]

end MetaMathlibExt.Complexity.NPComplete.RegularGrammarInequivalenceUnary
