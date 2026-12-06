/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import CSLibExt.Complexity.NPComplete.HomomorphicImageContextFreeGrammarsDefs

namespace MetaMathlibExt.Complexity.NPComplete.HomomorphicImageContextFreeGrammars

open MetaMathlibExt.BitstringEncoding (bitDecode bitDecode_bitEncode bitEncode)
open MetaMathlibExt.Complexity.NPComplete.ReynoldsCovering
  (ReynoldsCoveringInstance toEncodedCFG)

/-- The decision problem accepts an encoded instance exactly when it is well formed and feasible. -/
private theorem dec_bitEncode (i : ReynoldsCoveringInstance) :
    homomorphicImageDec (bitEncode i) = true ↔ ReynoldsCovering.WellFormed i ∧ HomomorphicImageFeasible i := by
  simp [homomorphicImageDec, bitDecode_bitEncode]

/-- The grammar `S → a` with one nonterminal and the terminal `0`. -/
private abbrev gA : ReynoldsCovering.GrammarData := (1, 0, [(0, [(true, 0)])])

/-- The grammar `S → a | b` with the terminals `0` and `1`. -/
private abbrev gAB : ReynoldsCovering.GrammarData := (1, 0, [(0, [(true, 0)]), (0, [(true, 1)])])

/-- Renaming the nonterminals by the identity keeps a production. -/
private theorem mapRule_id (r : ContextFreeRule ℕ ℕ) : Cslib.Language.mapRule id r = r := by
  obtain ⟨a, out⟩ := r
  have : Cslib.Language.mapSymbol (T := ℕ) (id : ℕ → ℕ) = id := by
    funext s
    cases s <;> rfl
  simp [Cslib.Language.mapRule, this]

/-- Every grammar is a homomorphic image of itself, by the identity. -/
private theorem self_feasible (k : ℕ) (g : ReynoldsCovering.GrammarData) :
    HomomorphicImageFeasible (k, g, g) :=
  ⟨id, fun _ h => h, rfl, fun r hr => by rw [mapRule_id]; exact hr,
    fun q hq => ⟨q, hq, mapRule_id q⟩⟩

/-- The one production `S → a` cannot map onto both `S → a` and `S → b`: terminals are kept. -/
private theorem ab_not_feasible : ¬ HomomorphicImageFeasible (2, gA, gAB) := by
  rintro ⟨f, -, -, -, hsurj⟩
  obtain ⟨r, hr, heq⟩ := hsurj ⟨0, [Symbol.terminal 1]⟩
    (by simp [toEncodedCFG, ReynoldsCovering.toSum, Cslib.Language.EncodedCFG.decodeRule,
      Cslib.Language.EncodedCFG.decodeSymbol])
  simp [toEncodedCFG, ReynoldsCovering.toSum, Cslib.Language.EncodedCFG.decodeRule,
    Cslib.Language.EncodedCFG.decodeSymbol] at hr
  subst hr
  simp [Cslib.Language.mapRule, Cslib.Language.mapSymbol] at heq

/-- The decision problem accepts `S → a` as a homomorphic image of itself. -/
example : homomorphicImageDec (bitEncode ((1, gA, gA) : ReynoldsCoveringInstance)) = true :=
  (dec_bitEncode _).2 ⟨by
    unfold ReynoldsCovering.WellFormed ReynoldsCovering.GrammarWellFormed; decide,
    self_feasible _ _⟩

/-- It rejects `S → a | b` as an image of `S → a`, a well-formed instance. -/
example : ReynoldsCovering.WellFormed ((2, gA, gAB) : ReynoldsCoveringInstance) ∧
    homomorphicImageDec (bitEncode ((2, gA, gAB) : ReynoldsCoveringInstance)) = false :=
  ⟨by unfold ReynoldsCovering.WellFormed ReynoldsCovering.GrammarWellFormed; decide, by
    simp [homomorphicImageDec, bitDecode_bitEncode, ab_not_feasible]⟩

/-- It rejects `S → a` over no terminals: the identity still maps it onto itself, and only the
terminal bound of well formedness rejects it. -/
example : HomomorphicImageFeasible ((0, gA, gA) : ReynoldsCoveringInstance) ∧
    homomorphicImageDec (bitEncode ((0, gA, gA) : ReynoldsCoveringInstance)) = false := by
  have hw : ¬ ReynoldsCovering.WellFormed ((0, gA, gA) : ReynoldsCoveringInstance) := by
    unfold ReynoldsCovering.WellFormed ReynoldsCovering.GrammarWellFormed; decide
  exact ⟨self_feasible _ _, by simp [homomorphicImageDec, bitDecode_bitEncode, hw]⟩

/-- A lone continuation bit is a truncated instance encoding. -/
example : homomorphicImageDec [true] = false := by
  have h : bitDecode (α := ReynoldsCoveringInstance) [true] = none := rfl
  simp [homomorphicImageDec, h]

end MetaMathlibExt.Complexity.NPComplete.HomomorphicImageContextFreeGrammars
