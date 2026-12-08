/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Batteries.Util.ProofWanted
public import Mathlib.Basic.Finite.Defs

@[expose] public section

namespace WantedExt.Logic.PublicAnnouncementLogicFormulasWanted

universe u v

inductive Formula (P : Type u) (A : Type v) where
  | atom (p : P) : Formula P A
  | neg (F : Formula P A) : Formula P A
  | conj (F G : Formula P A) : Formula P A
  | know (a : A) (F : Formula P A) : Formula P A
  | announce (F G : Formula P A) : Formula P A

def Formula.IsBasic {P : Type u} {A : Type v} : Formula P A → Prop
  | .atom _ => True
  | .neg F => F.IsBasic
  | .conj F G => F.IsBasic ∧ G.IsBasic
  | .know _ F => F.IsBasic
  | .announce _ _ => False

structure FormulaLanguages (P : Type u) (A : Type v) where
  publicAnnouncement : Set (Formula P A)
  basicModal : Set (Formula P A)
  imp : Formula P A → Formula P A → Formula P A
  iff : Formula P A → Formula P A → Formula P A
  bot : Formula P A

/-- The formulas of public announcement logic, the basic modal sublanguage, and their
Boolean abbreviations, for nonempty propositional letters `P`, finite nonempty agents `A`,
and a chosen letter `p₀`. The inductive syntax has exactly atoms, negation, conjunction,
knowledge, and announcements with both operands in the full language; the basic sublanguage
excludes announcements recursively. Neither language has common knowledge. Implication is
`¬(F ∧ ¬G)`, equivalence is `(F → G) ∧ (G → F)`, and falsity is `p₀ ∧ ¬p₀`.

Source: A. Baltag and B. Renne, "Dynamic Epistemic Logic", Stanford Encyclopedia of Philosophy,
§2.1, grammars (ML) and (PAL), https://plato.stanford.edu/entries/dynamic-epistemic/#PublAnnoLogi,
and Appendix A, "Kripke models for modal logic",
https://plato.stanford.edu/entries/dynamic-epistemic/appendix-A-kripke.html#Def-Kripke.
The source writes `[a]F` for `K_a F`. -/
def_wanted formulasOfPublicAnnouncementLogic (P : Type u) (A : Type v)
    [Nonempty P] [Finite A] [Nonempty A] (p₀ : P) :
    { L : FormulaLanguages P A //
      L.publicAnnouncement = Set.univ ∧
      L.basicModal = {F | F.IsBasic} ∧
      (∀ F G, L.imp F G = Formula.neg (Formula.conj F (Formula.neg G))) ∧
      (∀ F G, L.iff F G = Formula.conj (L.imp F G) (L.imp G F)) ∧
      L.bot = Formula.conj (Formula.atom p₀) (Formula.neg (Formula.atom p₀)) }

end WantedExt.Logic.PublicAnnouncementLogicFormulasWanted
