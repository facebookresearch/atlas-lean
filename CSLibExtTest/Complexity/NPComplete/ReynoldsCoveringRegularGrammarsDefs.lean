/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import CSLibExt.Complexity.NPComplete.ReynoldsCoveringRegularGrammarsDefs

namespace MetaMathlibExt.Complexity.NPComplete.ReynoldsCoveringRegularGrammars

open MetaMathlibExt.BitstringEncoding (bitDecode bitDecode_bitEncode bitEncode)

/-- The decision problem accepts an encoded instance exactly when it is well formed and feasible. -/
private theorem dec_bitEncode (i : ReynoldsCovering.ReynoldsCoveringInstance) :
    reynoldsCoveringRegularGrammarsDec (bitEncode i) = true ↔
      WellFormed i ∧ ReynoldsCovering.ReynoldsCoveringFeasible i := by
  simp [reynoldsCoveringRegularGrammarsDec, bitDecode_bitEncode]

open ReynoldsCovering
  (GrammarData toEncodedCFG toSum ReynoldsCoveringFeasible ReynoldsCoveringInstance)

/-- The grammar `S → a`, with one nonterminal. -/
private abbrev single (a : ℕ) : GrammarData := (1, 0, [(0, [(true, a)])])

/-- The identity renaming maps the production of `S → a` to itself. -/
private theorem single_covers (k a : ℕ) :
    ReynoldsCoveringFeasible ((k, single a, single a) : ReynoldsCoveringInstance) := by
  refine ⟨id, fun A hA => hA, rfl, fun r hr => ?_⟩
  obtain ⟨e, he, rfl⟩ := Cslib.Language.EncodedCFG.mem_toCFG_rules.1 hr
  simp only [toEncodedCFG, List.map_cons, List.map_nil, List.mem_singleton] at he
  subst he
  exact Cslib.Language.EncodedCFG.mem_toCFG_rules.2 ⟨_, List.mem_singleton_self _, rfl⟩

/-- Renaming fixes terminals, so `S → 0` is not covered by `S → 1`: the image of `S → 0` still
ends in the terminal `0`. -/
private theorem single_not_covers :
    ¬ ReynoldsCoveringFeasible ((2, single 0, single 1) : ReynoldsCoveringInstance) := by
  rintro ⟨f, -, -, hr⟩
  have h := hr _ (Cslib.Language.EncodedCFG.mem_toCFG_rules.2
    ⟨_, List.mem_singleton_self _, rfl⟩)
  obtain ⟨e, he, heq⟩ := Cslib.Language.EncodedCFG.mem_toCFG_rules.1 h
  simp only [toEncodedCFG, List.map_cons, List.map_nil, List.mem_singleton] at he
  subst he
  simp [Cslib.Language.EncodedCFG.decodeRule, Cslib.Language.EncodedCFG.decodeSymbol, toSum,
    Cslib.Language.mapRule] at heq

/-- The decision problem accepts `S → 0` covering itself; both grammars are right-linear. -/
example : reynoldsCoveringRegularGrammarsDec
    (bitEncode ((1, single 0, single 0) : ReynoldsCoveringInstance)) = true :=
  (dec_bitEncode _).2 ⟨⟨by simp only [ReynoldsCovering.WellFormed,
    ReynoldsCovering.GrammarWellFormed]; decide, by
      simp [IsRegularGrammar, IsRightLinearProduction], by
      simp [IsRegularGrammar, IsRightLinearProduction]⟩, single_covers 1 0⟩

/-- It rejects `S → 1` as a cover of `S → 0`, a well-formed instance over two letters. -/
example : WellFormed ((2, single 0, single 1) : ReynoldsCoveringInstance) ∧
    reynoldsCoveringRegularGrammarsDec
      (bitEncode ((2, single 0, single 1) : ReynoldsCoveringInstance)) = false := by
  refine ⟨⟨by simp only [ReynoldsCovering.WellFormed, ReynoldsCovering.GrammarWellFormed]; decide,
    by simp [IsRegularGrammar, IsRightLinearProduction],
    by simp [IsRegularGrammar, IsRightLinearProduction]⟩, ?_⟩
  cases hd : reynoldsCoveringRegularGrammarsDec
      (bitEncode ((2, single 0, single 1) : ReynoldsCoveringInstance))
  · rfl
  · exact absurd ((dec_bitEncode _).1 hd).2 single_not_covers

/-- Right-linear allows several terminals before the one final nonterminal: `S → 0 0 S` is
right-linear, `S → S 0` is not. -/
example : IsRightLinearProduction (0, [(true, 0), (true, 0), (false, 0)]) ∧
    ¬ IsRightLinearProduction (0, [(false, 0), (true, 0)]) := by
  simp [IsRightLinearProduction]

/-- Malformed: `S → S 0`, left-linear, covering itself. The identity renaming works and the
parent's checks pass, so the feasibility predicate alone accepts the instance; the right-linear
clause rejects it. -/
example : ReynoldsCovering.WellFormed
      ((1, (1, 0, [(0, [(false, 0), (true, 0)])]), (1, 0, [(0, [(false, 0), (true, 0)])])) :
        ReynoldsCoveringInstance) ∧
    ReynoldsCoveringFeasible
      ((1, (1, 0, [(0, [(false, 0), (true, 0)])]), (1, 0, [(0, [(false, 0), (true, 0)])])) :
        ReynoldsCoveringInstance) ∧
    ¬ WellFormed
      ((1, (1, 0, [(0, [(false, 0), (true, 0)])]), (1, 0, [(0, [(false, 0), (true, 0)])])) :
        ReynoldsCoveringInstance) := by
  refine ⟨by simp only [ReynoldsCovering.WellFormed, ReynoldsCovering.GrammarWellFormed]; decide,
    ⟨id, fun A hA => hA, rfl, fun r hr => ?_⟩, fun h => ?_⟩
  · obtain ⟨e, he, rfl⟩ := Cslib.Language.EncodedCFG.mem_toCFG_rules.1 hr
    simp only [toEncodedCFG, List.map_cons, List.map_nil, List.mem_singleton] at he
    subst he
    exact Cslib.Language.EncodedCFG.mem_toCFG_rules.2 ⟨_, List.mem_singleton_self _, rfl⟩
  · have := h.2.1 _ (List.mem_singleton_self _)
    simp [IsRightLinearProduction] at this

/-- A lone continuation bit is a truncated instance encoding. -/
example : reynoldsCoveringRegularGrammarsDec [true] = false := by
  have h : bitDecode (α := ReynoldsCovering.ReynoldsCoveringInstance) [true] = none := rfl
  simp [reynoldsCoveringRegularGrammarsDec, h]

end MetaMathlibExt.Complexity.NPComplete.ReynoldsCoveringRegularGrammars
