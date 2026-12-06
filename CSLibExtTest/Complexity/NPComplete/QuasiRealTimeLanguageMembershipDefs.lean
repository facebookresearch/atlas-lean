/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import CSLibExt.Complexity.NPComplete.QuasiRealTimeLanguageMembershipDefs

namespace MetaMathlibExt.Complexity.NPComplete.QuasiRealTimeLanguageMembership

open MetaMathlibExt.BitstringEncoding (bitDecode bitDecode_bitEncode bitEncode)

/-- The decision problem accepts an encoded instance exactly when it is well formed and feasible. -/
private theorem dec_bitEncode (i : QuasiRealTimeLanguageMembershipInstance) :
    quasiRealTimeLanguageMembershipDec (bitEncode i) = true ↔
      WellFormed i ∧ QuasiRealTimeLanguageMembershipFeasible i := by
  simp [quasiRealTimeLanguageMembershipDec, bitDecode_bitEncode]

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

/-- The decision problem accepts three copies of `S → 0` with `h 0 = 0` and `w = 0`. -/
example : quasiRealTimeLanguageMembershipDec
    (bitEncode ((1, g0, g0, g0, 1, [0], [0]) : QuasiRealTimeLanguageMembershipInstance)) =
      true := by
  apply (dec_bitEncode _).2
  refine ⟨?_, [0], by simp, g0_mem, g0_mem, g0_mem, rfl⟩
  simp only [WellFormed, GrammarWellFormed]
  decide

/-- It rejects a well-formed instance whose third grammar has no productions: no word lies in
all three languages. -/
example : quasiRealTimeLanguageMembershipDec
    (bitEncode ((1, g0, g0, gEmpty, 1, [0], [0]) : QuasiRealTimeLanguageMembershipInstance)) =
      false := by
  have hw : WellFormed ((1, g0, g0, gEmpty, 1, [0], [0]) :
      QuasiRealTimeLanguageMembershipInstance) := by
    simp only [WellFormed, GrammarWellFormed]
    decide
  have hf : ¬ QuasiRealTimeLanguageMembershipFeasible ((1, g0, g0, gEmpty, 1, [0], [0]) :
      QuasiRealTimeLanguageMembershipInstance) := fun ⟨x, _, _, _, h3, _⟩ => gEmpty_not_mem x h3
  cases hd : quasiRealTimeLanguageMembershipDec (bitEncode ((1, g0, g0, gEmpty, 1, [0], [0]) :
      QuasiRealTimeLanguageMembershipInstance))
  · rfl
  · exact absurd ((dec_bitEncode _).1 hd).2 hf

/-- `w` is the image of the generated word, not the word itself: with `h 0 = 1` the word `0`
of all three grammars yields `w = 1`. -/
example : QuasiRealTimeLanguageMembershipFeasible
    ((1, g0, g0, g0, 2, [1], [1]) : QuasiRealTimeLanguageMembershipInstance) :=
  ⟨[0], by simp, g0_mem, g0_mem, g0_mem, rfl⟩

/-- Malformed: `h` lists no image for letter `0`. `QuasiRealTimeLanguageMembershipFeasible`
then reads the image as `0`, so the feasibility predicate alone accepts the instance;
`WellFormed` rejects it for its missing image. -/
example : QuasiRealTimeLanguageMembershipFeasible
      ((1, g0, g0, g0, 1, [], [0]) : QuasiRealTimeLanguageMembershipInstance) ∧
    quasiRealTimeLanguageMembershipDec
      (bitEncode ((1, g0, g0, g0, 1, [], [0]) : QuasiRealTimeLanguageMembershipInstance)) =
        false := by
  refine ⟨⟨[0], by simp, g0_mem, g0_mem, g0_mem, rfl⟩, ?_⟩
  cases hd : quasiRealTimeLanguageMembershipDec (bitEncode ((1, g0, g0, g0, 1, [], [0]) :
      QuasiRealTimeLanguageMembershipInstance))
  · rfl
  · exact absurd ((dec_bitEncode _).1 hd).1.2.2.2.1 (by decide)

/-- Malformed: a letter of `w` outside `Γ`, and a grammar using a terminal outside `Σ`. -/
example : ¬ WellFormed ((1, g0, g0, g0, 1, [0], [1]) : QuasiRealTimeLanguageMembershipInstance) ∧
    ¬ WellFormed ((1, (1, 0, [(0, [(true, 3)])]), g0, g0, 1, [0], [0]) :
      QuasiRealTimeLanguageMembershipInstance) := by
  simp only [WellFormed, GrammarWellFormed]
  decide

/-- A lone continuation bit is a truncated instance encoding. -/
example : quasiRealTimeLanguageMembershipDec [true] = false := by
  have h : bitDecode (α := QuasiRealTimeLanguageMembershipInstance) [true] = none := rfl
  simp [quasiRealTimeLanguageMembershipDec, h]

end MetaMathlibExt.Complexity.NPComplete.QuasiRealTimeLanguageMembership
