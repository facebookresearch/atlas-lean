/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Logics.Epistemic.Translation

/-!
# Derived connectives and the basic sublanguage of the announcement language

The announcement language `AnnFormula` without common knowledge is built from atoms, falsity,
implication, knowledge and announcements. This file adds negation, conjunction and equivalence
as abbreviations on that basis, and the basic modal sublanguage of the formulas without
announcements.

Source: A. Baltag and B. Renne, "Dynamic Epistemic Logic", *Stanford Encyclopedia of
Philosophy*, §2.1, grammars (ML) and (PAL).
-/

@[expose] public section

namespace Cslib
namespace Epistemic

universe v w

variable {Atom : Type v} {Agent : Type w}

-- Negation: `¬φ` abbreviates `φ → ⊥`.
def AnnFormula.neg (φ : AnnFormula Atom Agent) : AnnFormula Atom Agent :=
  .imp φ .bot

-- Conjunction: `φ ∧ ψ` abbreviates `¬(φ → ¬ψ)`.
def AnnFormula.conj (φ ψ : AnnFormula Atom Agent) : AnnFormula Atom Agent :=
  (AnnFormula.imp φ ψ.neg).neg

-- Equivalence: `φ ↔ ψ` abbreviates `(φ → ψ) ∧ (ψ → φ)`.
def AnnFormula.iff (φ ψ : AnnFormula Atom Agent) : AnnFormula Atom Agent :=
  (AnnFormula.imp φ ψ).conj (AnnFormula.imp ψ φ)

/-- **Basic formulas of the announcement language.** A formula of the announcement language
without common knowledge is basic when it contains no announcement: atoms and falsity are
basic, an implication is basic when both its sides are, a knowledge formula `K_i φ` is basic
when `φ` is, and no announcement `[φ!]ψ` is basic. The basic formulas form the basic modal
sublanguage. -/
def AnnFormula.IsBasic : AnnFormula Atom Agent → Prop
  | .atom _ => True
  | .bot => True
  | .imp φ ψ => φ.IsBasic ∧ ψ.IsBasic
  | .know _ φ => φ.IsBasic
  | .announce _ _ => False

end Epistemic
end Cslib
