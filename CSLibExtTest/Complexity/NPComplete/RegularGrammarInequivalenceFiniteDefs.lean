/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import CSLibExt.Complexity.NPComplete.RegularGrammarInequivalenceFiniteDefs

namespace MetaMathlibExt.Complexity.NPComplete.RegularGrammarInequivalenceFinite

open MetaMathlibExt.BitstringEncoding (bitDecode bitDecode_bitEncode bitEncode)
open MetaMathlibExt.Complexity.NPComplete.ReynoldsCovering
open MetaMathlibExt.Complexity.NPComplete.RegularGrammarInequivalenceUnary

/-- The decision problem accepts an encoded instance exactly when it is well formed and feasible. -/
private theorem dec_bitEncode (i : ReynoldsCoveringInstance) :
    regularGrammarInequivalenceFiniteDec (bitEncode i) = true ↔
      WellFormed i ∧ RegularGrammarInequivalenceFeasible i := by
  simp [regularGrammarInequivalenceFiniteDec, bitDecode_bitEncode]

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

/-- Both languages are finite: `{0}` and the empty language. -/
private theorem finite_langs : Set.Finite (toEncodedCFG g0).language ∧
    Set.Finite (toEncodedCFG gEmpty).language :=
  ⟨(Set.finite_singleton [0]).subset fun _ hx => g0_only hx,
    Set.finite_empty.subset fun x hx => (gEmpty_not_mem x hx).elim⟩

/-- The decision problem accepts `S → 0` against the grammar without productions. -/
example : regularGrammarInequivalenceFiniteDec
    (bitEncode ((1, g0, gEmpty) : ReynoldsCoveringInstance)) = true :=
  (dec_bitEncode _).2 ⟨⟨by simp only [GrammarWellFormed]; decide,
    by simp only [GrammarWellFormed]; decide, g0_regular.1, g0_regular.2, finite_langs.1,
    finite_langs.2⟩, g0_ne_gEmpty⟩

/-- It rejects `S → 0` against itself: equal grammars generate equal languages. -/
example : WellFormed ((1, g0, g0) : ReynoldsCoveringInstance) ∧
    regularGrammarInequivalenceFiniteDec (bitEncode ((1, g0, g0) : ReynoldsCoveringInstance)) =
      false := by
  refine ⟨⟨by simp only [GrammarWellFormed]; decide, by simp only [GrammarWellFormed]; decide,
    g0_regular.1, g0_regular.1, finite_langs.1, finite_langs.1⟩, ?_⟩
  cases hd : regularGrammarInequivalenceFiniteDec
      (bitEncode ((1, g0, g0) : ReynoldsCoveringInstance))
  · rfl
  · exact absurd ((dec_bitEncode _).1 hd).2 (fun h => h rfl)

/-- The regular grammar `S → 0 S | 0`. -/
private abbrev gStar : GrammarData := (1, 0, [(0, [(true, 0), (false, 0)]), (0, [(true, 0)])])

/-- `S → 0 S | 0` derives `0ⁿ S` for every `n`. -/
private theorem gStar_derives (n : ℕ) : (toEncodedCFG gStar).toCFG.Derives
    [Symbol.nonterminal 0] (List.replicate n (Symbol.terminal 0) ++ [Symbol.nonterminal 0]) := by
  induction n with
  | zero => exact Relation.ReflTransGen.refl
  | succ n ih =>
    have hp : (toEncodedCFG gStar).toCFG.Produces [Symbol.nonterminal 0]
        [Symbol.terminal 0, Symbol.nonterminal 0] :=
      ⟨_, Cslib.Language.EncodedCFG.mem_toCFG_rules.2 ⟨_, List.mem_cons_self .., rfl⟩,
        ContextFreeRule.Rewrites.input_output⟩
    have := ih.trans_produces (hp.append_left (List.replicate n (Symbol.terminal 0)))
    rwa [List.replicate_succ', List.append_assoc]

/-- `S → 0 S | 0` generates `0ⁿ⁺¹` for every `n`. -/
private theorem gStar_mem (n : ℕ) : List.replicate (n + 1) 0 ∈ (toEncodedCFG gStar).language := by
  have hp : (toEncodedCFG gStar).toCFG.Produces [Symbol.nonterminal 0] [Symbol.terminal 0] :=
    ⟨_, Cslib.Language.EncodedCFG.mem_toCFG_rules.2 ⟨(0, [.inr 0]), by decide, rfl⟩,
      ContextFreeRule.Rewrites.input_output⟩
  have := (gStar_derives n).trans_produces (hp.append_left (List.replicate n (Symbol.terminal 0)))
  rw [Cslib.Language.EncodedCFG.mem_language_iff, List.replicate_succ', List.map_append,
    List.map_replicate]
  exact this

/-- Malformed: `S → 0 S | 0` generates the infinite language `0⁺`. It differs from the empty
language and is regular, so the feasibility predicate and the other clauses accept the
instance; the finiteness clause rejects it. -/
example : RegularGrammarInequivalenceFeasible ((1, gStar, gEmpty) : ReynoldsCoveringInstance) ∧
    ¬ WellFormed ((1, gStar, gEmpty) : ReynoldsCoveringInstance) := by
  refine ⟨fun h => gEmpty_not_mem [0] (h ▸ gStar_mem 0), fun h => ?_⟩
  refine Set.infinite_of_injective_forall_mem (f := fun n => List.replicate (n + 1) 0)
    (fun a b hab => ?_) gStar_mem h.2.2.2.2.1
  simpa using congrArg List.length hab

/-- The regular-form clause is checked too: `S → 0 0` is rejected. -/
example : ¬ WellFormed ((1, (1, 0, [(0, [(true, 0), (true, 0)])]), gEmpty) :
    ReynoldsCoveringInstance) := fun h => by
  have := h.2.2.1 _ (List.mem_singleton_self _)
  simp [isRegularRhs] at this

/-- A lone continuation bit is a truncated instance encoding. -/
example : regularGrammarInequivalenceFiniteDec [true] = false := by
  have h : bitDecode (α := ReynoldsCoveringInstance) [true] = none := rfl
  simp [regularGrammarInequivalenceFiniteDec, h]

end MetaMathlibExt.Complexity.NPComplete.RegularGrammarInequivalenceFinite
