/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Batteries.Util.ProofWanted
public import CSLibExt.Languages.LogicProgramming.NormalProgram.Basic

/-!
# Tight finite ground normal programs
-/

@[expose] public section

namespace Cslib.LogicProgramming.NormalProgram.Wanted

/-- **Tight finite ground normal programs.** A tightness predicate, characterized by the
existence of one natural-valued level mapping shared by all rules: every positive body atom
has strictly smaller level than its rule's head. Negative bodies are unrestricted, and the
atom type need not be finite or inhabited. Since a normal program has finitely many rules
with finite bodies, natural-valued levels suffice in place of ordinal-valued levels.

Sources: V. Lifschitz, "Foundations of logic programming", in G. Brewka (ed.),
*Principles of Knowledge Representation*, CSLI Publications, 1996, Section 3.2,
p. 26, before Proposition 3.5; E. Erdem and V. Lifschitz, "Tight logic programs",
arXiv:cs/0302038, 2003, Section 5, pp. 7–8. -/
public def_wanted tightness (α : Type*) :
    { isTight : NormalProgram α → Prop // ∀ P : NormalProgram α,
      isTight P ↔ ∃ level : α → ℕ, ∀ r ∈ P, ∀ a ∈ r.pos, level a < level r.head }

end Cslib.LogicProgramming.NormalProgram.Wanted
