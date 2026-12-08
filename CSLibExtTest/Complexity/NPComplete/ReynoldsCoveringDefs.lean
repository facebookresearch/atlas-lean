/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import CSLibExt.Complexity.NPComplete.ReynoldsCoveringDefs

namespace MetaMathlibExt.Complexity.NPComplete.ReynoldsCovering

open MetaMathlibExt.BitstringEncoding (bitDecode bitDecode_bitEncode bitEncode)

/-- The decision problem accepts an encoded instance exactly when it is well formed and feasible. -/
private theorem dec_bitEncode (i : ReynoldsCoveringInstance) :
    reynoldsCoveringDec (bitEncode i) = true ↔ WellFormed i ∧ ReynoldsCoveringFeasible i := by
  simp [reynoldsCoveringDec, bitDecode_bitEncode]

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

/-- The decision problem accepts `S → 0` covering itself. -/
example : reynoldsCoveringDec
    (bitEncode ((1, single 0, single 0) : ReynoldsCoveringInstance)) = true :=
  (dec_bitEncode _).2 ⟨by simp only [WellFormed, GrammarWellFormed]; decide, single_covers 1 0⟩

/-- It rejects `S → 1` as a cover of `S → 0`, a well-formed instance over two letters. -/
example : WellFormed ((2, single 0, single 1) : ReynoldsCoveringInstance) ∧
    reynoldsCoveringDec (bitEncode ((2, single 0, single 1) : ReynoldsCoveringInstance)) =
      false := by
  refine ⟨by simp only [WellFormed, GrammarWellFormed]; decide, ?_⟩
  cases hd : reynoldsCoveringDec
      (bitEncode ((2, single 0, single 1) : ReynoldsCoveringInstance))
  · rfl
  · exact absurd ((dec_bitEncode _).1 hd).2 single_not_covers

/-- The renaming may merge nonterminals: `S → a A`, `A → a` (two nonterminals) is covered by
`S → a S | a` (one) with every nonterminal sent to `0`. -/
example : ReynoldsCoveringFeasible ((1, (2, 0, [(0, [(true, 0), (false, 1)]), (1, [(true, 0)])]),
    (1, 0, [(0, [(true, 0), (false, 0)]), (0, [(true, 0)])])) : ReynoldsCoveringInstance) := by
  refine ⟨fun _ => 0, fun _ _ => Nat.one_pos, rfl, fun r hr => ?_⟩
  obtain ⟨e, he, rfl⟩ := Cslib.Language.EncodedCFG.mem_toCFG_rules.1 hr
  simp only [toEncodedCFG, List.map_cons, List.map_nil, List.mem_cons, List.not_mem_nil,
    or_false] at he
  rcases he with rfl | rfl
  · exact Cslib.Language.EncodedCFG.mem_toCFG_rules.2 ⟨(0, [.inr 0, .inl 0]), by decide, rfl⟩
  · exact Cslib.Language.EncodedCFG.mem_toCFG_rules.2 ⟨(0, [.inr 0]), by decide, rfl⟩

/-- Malformed: `G₁` starts at nonterminal `5` of its one nonterminal. Sending `5` to `0` covers
it, so the feasibility predicate alone accepts the instance; `WellFormed` rejects it. -/
example : ReynoldsCoveringFeasible ((1, (1, 5, []), (1, 0, [])) : ReynoldsCoveringInstance) ∧
    reynoldsCoveringDec (bitEncode ((1, (1, 5, []), (1, 0, [])) : ReynoldsCoveringInstance)) =
      false := by
  refine ⟨⟨fun _ => 0, fun _ _ => Nat.one_pos, rfl, fun r hr => ?_⟩, ?_⟩
  · obtain ⟨e, he, -⟩ := Cslib.Language.EncodedCFG.mem_toCFG_rules.1 hr
    simp [toEncodedCFG] at he
  · cases hd : reynoldsCoveringDec
        (bitEncode ((1, (1, 5, []), (1, 0, [])) : ReynoldsCoveringInstance))
    · rfl
    · exact absurd ((dec_bitEncode _).1 hd).1 (by simp only [WellFormed, GrammarWellFormed]; decide)

/-- A lone continuation bit is a truncated instance encoding. -/
example : reynoldsCoveringDec [true] = false := by
  have h : bitDecode (α := ReynoldsCoveringInstance) [true] = none := rfl
  simp [reynoldsCoveringDec, h]

end MetaMathlibExt.Complexity.NPComplete.ReynoldsCovering
