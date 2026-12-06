/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import CSLibExt.Complexity.NPComplete.SingleLetterCFLMembershipDefs

namespace MetaMathlibExt.Complexity.NPComplete.SingleLetterCFLMembership

open MetaMathlibExt.BitstringEncoding (bitDecode bitDecode_bitEncode bitEncode)
open MetaMathlibExt.Complexity.NPComplete.QuasiRealTimeLanguageMembership
  (GrammarData toEncodedCFG GrammarWellFormed)

/-- The decision problem accepts an encoded instance exactly when it is well formed and feasible. -/
private theorem dec_bitEncode (i : SingleLetterCFLMembershipInstance) :
    singleLetterCFLMembershipDec (bitEncode i) = true ↔
      WellFormed i ∧ SingleLetterCFLMembershipFeasible i := by
  simp [singleLetterCFLMembershipDec, bitDecode_bitEncode]

/-- The grammar `S → 0`, with one nonterminal. -/
private abbrev g0 : GrammarData := (1, 0, [(0, [(true, 0)])])

/-- `S → 0` generates the word `0`. -/
private theorem g0_mem : [0] ∈ (toEncodedCFG g0).language :=
  Cslib.Language.EncodedCFG.mem_language_iff.2 (ContextFreeGrammar.Produces.single
    ⟨_, Cslib.Language.EncodedCFG.mem_toCFG_rules.2 ⟨_, List.mem_singleton_self _, rfl⟩,
      ContextFreeRule.Rewrites.input_output⟩)

/-- `S → 0` generates only the word `0`. -/
private theorem g0_only {x : List ℕ} (h : x ∈ (toEncodedCFG g0).language) : x = [0] := by
  rw [Cslib.Language.EncodedCFG.mem_language_iff] at h
  rcases Relation.ReflTransGen.cases_head h with h | ⟨u, ⟨r, hr, hrw⟩, hrest⟩
  · cases x with
    | nil => simp at h
    | cons _ _ => simp at h
  · obtain ⟨e, he, rfl⟩ := Cslib.Language.EncodedCFG.mem_toCFG_rules.1 hr
    simp only [toEncodedCFG, List.map_cons, List.map_nil, List.mem_singleton] at he
    subst he
    cases hrw with
    | head =>
      rcases Relation.ReflTransGen.cases_head hrest with h | ⟨_, ⟨r', _, hrw'⟩, _⟩
      · change [Symbol.terminal 0] = List.map Symbol.terminal x at h
        rcases x with _ | ⟨a, _ | ⟨b, t⟩⟩ <;> simp at h
        rw [h]
      · change r'.Rewrites [Symbol.terminal 0] _ at hrw'
        cases hrw' with
        | cons _ h => cases h
    | cons _ h => cases h

/-- `S → 0` generates `0¹`. -/
example : singleLetterCFLMembershipDec
    (bitEncode ((g0, 1) : SingleLetterCFLMembershipInstance)) = true :=
  (dec_bitEncode _).2 ⟨⟨by simp only [GrammarWellFormed]; decide, by decide⟩, g0_mem⟩

/-- `S → 0` generates only `0`, so not `0²`. -/
example : WellFormed ((g0, 2) : SingleLetterCFLMembershipInstance) ∧
    singleLetterCFLMembershipDec (bitEncode ((g0, 2) : SingleLetterCFLMembershipInstance)) =
      false := by
  refine ⟨⟨by simp only [GrammarWellFormed]; decide, by decide⟩, ?_⟩
  cases hd : singleLetterCFLMembershipDec
      (bitEncode ((g0, 2) : SingleLetterCFLMembershipInstance))
  · rfl
  · exact absurd (g0_only ((dec_bitEncode _).1 hd).2) (by decide)

/-- Malformed: exponent `0` with the grammar `S → ε`. The grammar generates the empty word `0⁰`,
so the feasibility predicate alone accepts the instance; `WellFormed` requires `0 < K`. -/
example : SingleLetterCFLMembershipFeasible
      (((1, 0, [(0, [])]), 0) : SingleLetterCFLMembershipInstance) ∧
    ¬ WellFormed (((1, 0, [(0, [])]), 0) : SingleLetterCFLMembershipInstance) :=
  ⟨Cslib.Language.EncodedCFG.mem_language_iff.2 (ContextFreeGrammar.Produces.single
    ⟨_, Cslib.Language.EncodedCFG.mem_toCFG_rules.2 ⟨_, List.mem_singleton_self _, rfl⟩,
      ContextFreeRule.Rewrites.input_output⟩), fun h => absurd h.2 (by decide)⟩

/-- Malformed: the terminal `1` outside the one-letter alphabet `{0}`. -/
example : ¬ WellFormed (((1, 0, [(0, [(true, 1)])]), 1) : SingleLetterCFLMembershipInstance) :=
  fun h => absurd h.1 (by simp only [GrammarWellFormed]; decide)

/-- A lone continuation bit is a truncated instance encoding. -/
example : singleLetterCFLMembershipDec [true] = false := by
  have h : bitDecode (α := SingleLetterCFLMembershipInstance) [true] = none := rfl
  simp [singleLetterCFLMembershipDec, h]

end MetaMathlibExt.Complexity.NPComplete.SingleLetterCFLMembership
