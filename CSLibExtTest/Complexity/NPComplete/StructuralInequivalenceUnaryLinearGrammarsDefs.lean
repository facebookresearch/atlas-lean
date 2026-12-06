/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import CSLibExt.Complexity.NPComplete.StructuralInequivalenceUnaryLinearGrammarsDefs

namespace MetaMathlibExt.Complexity.NPComplete.StructuralInequivalenceUnaryLinearGrammars

open MetaMathlibExt.BitstringEncoding (bitDecode bitDecode_bitEncode bitEncode)
open MetaMathlibExt.Complexity.NPComplete.QuasiRealTimeLanguageMembership
  (GrammarData toEncodedCFG GrammarWellFormed)

/-- The decision problem accepts an encoded instance exactly when it is well formed and feasible. -/
private theorem dec_bitEncode (i : StructuralInequivalenceUnaryLinearGrammarsInstance) :
    structuralInequivalenceUnaryLinearGrammarsDec (bitEncode i) = true ↔
      WellFormed i ∧ StructuralInequivalenceUnaryLinearGrammarsFeasible i := by
  simp [structuralInequivalenceUnaryLinearGrammarsDec, bitDecode_bitEncode]

/-- The grammar `S → 0`, with one nonterminal. -/
private abbrev g0 : GrammarData := (1, 0, [(0, [(true, 0)])])

/-- The grammar with one nonterminal and no productions. -/
private abbrev gEmpty : GrammarData := (1, 0, [])

/-- With `k = 1`, parenthesizing `S → 0` gives `S → ( 0 )` with `(` the terminal `1` and `)`
the terminal `2`. -/
example : parenthesize 1 g0 = (1, 0, [(0, [(true, 1), (true, 0), (true, 2)])]) := rfl

/-- The parenthesized `S → 0` generates `1 0 2`. -/
private theorem paren_g0_mem : [1, 0, 2] ∈ (toEncodedCFG (parenthesize 1 g0)).language :=
  Cslib.Language.EncodedCFG.mem_language_iff.2 (ContextFreeGrammar.Produces.single
    ⟨_, Cslib.Language.EncodedCFG.mem_toCFG_rules.2 ⟨_, List.mem_singleton_self _, rfl⟩,
      ContextFreeRule.Rewrites.input_output⟩)

/-- A grammar without productions, parenthesized or not, generates no word. -/
private theorem paren_gEmpty_not_mem (x : List ℕ) :
    x ∉ (toEncodedCFG (parenthesize 1 gEmpty)).language := by
  intro h
  rw [Cslib.Language.EncodedCFG.mem_language_iff] at h
  rcases Relation.ReflTransGen.cases_head h with h | ⟨_, ⟨r, hr, _⟩, _⟩
  · cases x with
    | nil => simp at h
    | cons _ _ => simp at h
  · simp [toEncodedCFG, parenthesize] at hr

/-- The parenthesized languages of `S → 0` and of the grammar without productions differ. -/
private theorem g0_gEmpty_ineq :
    StructuralInequivalenceUnaryLinearGrammarsFeasible (1, g0, gEmpty) :=
  fun h => paren_gEmpty_not_mem _ (h ▸ paren_g0_mem)

/-- Both grammars are well formed and linear over the one-letter alphabet. -/
private theorem g0_gEmpty_wf : WellFormed (1, g0, gEmpty) := by
  simp only [WellFormed, GrammarWellFormed, IsLinear]
  decide

/-- The decision problem accepts `S → 0` against the grammar without productions. -/
example : structuralInequivalenceUnaryLinearGrammarsDec
    (bitEncode ((1, g0, gEmpty) : StructuralInequivalenceUnaryLinearGrammarsInstance)) = true :=
  (dec_bitEncode _).2 ⟨g0_gEmpty_wf, g0_gEmpty_ineq⟩

/-- It rejects `S → 0` against itself: equal grammars have equal parenthesized languages. -/
example : WellFormed ((1, g0, g0) : StructuralInequivalenceUnaryLinearGrammarsInstance) ∧
    structuralInequivalenceUnaryLinearGrammarsDec
      (bitEncode ((1, g0, g0) : StructuralInequivalenceUnaryLinearGrammarsInstance)) = false := by
  refine ⟨by simp only [WellFormed, GrammarWellFormed, IsLinear]; decide, ?_⟩
  cases hd : structuralInequivalenceUnaryLinearGrammarsDec
      (bitEncode ((1, g0, g0) : StructuralInequivalenceUnaryLinearGrammarsInstance))
  · rfl
  · exact absurd ((dec_bitEncode _).1 hd).2 (fun h => h rfl)

/-- Linear means at most one nonterminal per right side: `S → S S` is not linear. -/
example : ¬ IsLinear (1, 0, [(0, [(false, 0), (false, 0)])]) := by
  simp [IsLinear]

/-- Malformed: a two-letter alphabet. The parenthesized languages still differ, so the
feasibility predicate alone accepts the instance; `WellFormed` requires `k = 1`. -/
example : StructuralInequivalenceUnaryLinearGrammarsFeasible (2, g0, gEmpty) ∧
    ¬ WellFormed ((2, g0, gEmpty) : StructuralInequivalenceUnaryLinearGrammarsInstance) := by
  refine ⟨fun h => ?_, fun h => absurd h.1 (by decide)⟩
  have hmem : [2, 0, 3] ∈ (toEncodedCFG (parenthesize 2 g0)).language :=
    Cslib.Language.EncodedCFG.mem_language_iff.2 (ContextFreeGrammar.Produces.single
      ⟨_, Cslib.Language.EncodedCFG.mem_toCFG_rules.2 ⟨_, List.mem_singleton_self _, rfl⟩,
        ContextFreeRule.Rewrites.input_output⟩)
  rw [h, Cslib.Language.EncodedCFG.mem_language_iff] at hmem
  rcases Relation.ReflTransGen.cases_head hmem with h | ⟨_, ⟨r, hr, _⟩, _⟩
  · simp at h
  · simp [toEncodedCFG, parenthesize] at hr

/-- A lone continuation bit is a truncated instance encoding. -/
example : structuralInequivalenceUnaryLinearGrammarsDec [true] = false := by
  have h : bitDecode (α := StructuralInequivalenceUnaryLinearGrammarsInstance) [true] = none := rfl
  simp [structuralInequivalenceUnaryLinearGrammarsDec, h]

end MetaMathlibExt.Complexity.NPComplete.StructuralInequivalenceUnaryLinearGrammars
