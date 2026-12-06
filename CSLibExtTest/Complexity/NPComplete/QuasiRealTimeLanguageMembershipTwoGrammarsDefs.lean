/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import CSLibExt.Complexity.NPComplete.QuasiRealTimeLanguageMembershipTwoGrammarsDefs

namespace MetaMathlibExt.Complexity.NPComplete.QuasiRealTimeLanguageMembershipTwoGrammars

open MetaMathlibExt.BitstringEncoding (bitDecode bitDecode_bitEncode bitEncode)
open MetaMathlibExt.Complexity.NPComplete.QuasiRealTimeLanguageMembership
  (GrammarData toEncodedCFG GrammarWellFormed)

/-- The decision problem accepts an encoded instance exactly when it is well formed and feasible. -/
private theorem dec_bitEncode (i : QuasiRealTimeLanguageMembershipTwoGrammarsInstance) :
    quasiRealTimeLanguageMembershipTwoGrammarsDec (bitEncode i) = true ↔
      WellFormed i ∧ QuasiRealTimeLanguageMembershipTwoGrammarsFeasible i := by
  simp [quasiRealTimeLanguageMembershipTwoGrammarsDec, bitDecode_bitEncode]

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

/-- The decision problem accepts two copies of `S → 0` with `h 0 = 0` and `w = 0`. -/
example : quasiRealTimeLanguageMembershipTwoGrammarsDec
    (bitEncode ((1, g0, g0, 1, [0], [0]) : QuasiRealTimeLanguageMembershipTwoGrammarsInstance)) =
      true := by
  apply (dec_bitEncode _).2
  refine ⟨?_, [0], by simp, g0_mem, g0_mem, rfl⟩
  simp only [WellFormed, GrammarWellFormed]
  decide

/-- It rejects a well-formed instance whose second grammar has no productions: no word lies in
both languages. -/
example : quasiRealTimeLanguageMembershipTwoGrammarsDec
    (bitEncode ((1, g0, gEmpty, 1, [0], [0]) :
      QuasiRealTimeLanguageMembershipTwoGrammarsInstance)) = false := by
  have hf : ¬ QuasiRealTimeLanguageMembershipTwoGrammarsFeasible ((1, g0, gEmpty, 1, [0], [0]) :
      QuasiRealTimeLanguageMembershipTwoGrammarsInstance) := fun ⟨x, _, _, h2, _⟩ =>
    gEmpty_not_mem x h2
  cases hd : quasiRealTimeLanguageMembershipTwoGrammarsDec
      (bitEncode ((1, g0, gEmpty, 1, [0], [0]) :
        QuasiRealTimeLanguageMembershipTwoGrammarsInstance))
  · rfl
  · exact absurd ((dec_bitEncode _).1 hd).2 hf

/-- The instance with no productions in the second grammar is well formed. -/
example : WellFormed ((1, g0, gEmpty, 1, [0], [0]) :
    QuasiRealTimeLanguageMembershipTwoGrammarsInstance) := by
  simp only [WellFormed, GrammarWellFormed]
  decide

/-- `w` is the image of the generated word, not the word itself: with `h 0 = 1` the word `0`
of both grammars yields `w = 1`. -/
example : QuasiRealTimeLanguageMembershipTwoGrammarsFeasible
    ((1, g0, g0, 2, [1], [1]) : QuasiRealTimeLanguageMembershipTwoGrammarsInstance) :=
  ⟨[0], by simp, g0_mem, g0_mem, rfl⟩

/-- Malformed: `h` lists no image for letter `0`. The feasibility predicate then reads the image
as `0`, so it alone accepts the instance; `WellFormed` rejects it for its missing image. -/
example : QuasiRealTimeLanguageMembershipTwoGrammarsFeasible
      ((1, g0, g0, 1, [], [0]) : QuasiRealTimeLanguageMembershipTwoGrammarsInstance) ∧
    quasiRealTimeLanguageMembershipTwoGrammarsDec
      (bitEncode ((1, g0, g0, 1, [], [0]) :
        QuasiRealTimeLanguageMembershipTwoGrammarsInstance)) = false := by
  refine ⟨⟨[0], by simp, g0_mem, g0_mem, rfl⟩, ?_⟩
  cases hd : quasiRealTimeLanguageMembershipTwoGrammarsDec
      (bitEncode ((1, g0, g0, 1, [], [0]) :
        QuasiRealTimeLanguageMembershipTwoGrammarsInstance))
  · rfl
  · exact absurd ((dec_bitEncode _).1 hd).1.2.2.1 (by decide)

/-- Malformed: a letter of `w` outside `Γ`, and a start symbol outside the nonterminals. -/
example : ¬ WellFormed ((1, g0, g0, 1, [0], [1]) :
      QuasiRealTimeLanguageMembershipTwoGrammarsInstance) ∧
    ¬ WellFormed ((1, (1, 1, []), g0, 1, [0], [0]) :
      QuasiRealTimeLanguageMembershipTwoGrammarsInstance) := by
  simp only [WellFormed, GrammarWellFormed]
  decide

/-- A lone continuation bit is a truncated instance encoding. -/
example : quasiRealTimeLanguageMembershipTwoGrammarsDec [true] = false := by
  have h : bitDecode (α := QuasiRealTimeLanguageMembershipTwoGrammarsInstance) [true] = none := rfl
  simp [quasiRealTimeLanguageMembershipTwoGrammarsDec, h]

end MetaMathlibExt.Complexity.NPComplete.QuasiRealTimeLanguageMembershipTwoGrammars
