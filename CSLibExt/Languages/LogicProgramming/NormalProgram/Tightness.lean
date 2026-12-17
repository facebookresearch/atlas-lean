/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Languages.LogicProgramming.NormalProgram.Basic

/-!
# Tight finite ground normal programs

A finite ground normal program is tight when one natural-valued level mapping puts every positive
body atom of every rule strictly below the rule's head.
-/

@[expose] public section

namespace Cslib.LogicProgramming.NormalProgram.Wanted

/-- **Tight finite ground normal programs.** A tightness predicate, characterized by the
existence of one natural-valued level mapping shared by all rules: every positive body atom
has strictly smaller level than its rule's head. Negative bodies are unrestricted, and the
atom type need not be finite or inhabited.
Lifschitz's level mapping is ordinal-valued (§2.5, p. 15); this finite-program definition
uses natural-valued levels.

Sources: V. Lifschitz, "Foundations of logic programming", in G. Brewka (ed.),
*Principles of Knowledge Representation*, CSLI Publications, 1996, Section 3.2,
p. 26, before Proposition 3.5; E. Erdem and V. Lifschitz, "Tight logic programs",
arXiv:cs/0302038, 2003, Section 5, pp. 7–8. -/
def tightness (α : Type*) :
    { isTight : NormalProgram α → Prop // ∀ P : NormalProgram α,
      isTight P ↔ ∃ level : α → ℕ, ∀ r ∈ P, ∀ a ∈ r.pos, level a < level r.head } :=
  ⟨fun P => ∃ level : α → ℕ, ∀ r ∈ P, ∀ a ∈ r.pos, level a < level r.head, fun _ => Iff.rfl⟩

end Cslib.LogicProgramming.NormalProgram.Wanted
