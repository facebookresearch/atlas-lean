/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Batteries.Util.ProofWanted
public import Mathlib.Computability.RegularExpressions
public import Mathlib.Data.Set.Finite.Basic

@[expose] public section

namespace RegularExpression.DerivativesModuloACIWanted

/-- The least congruence on regular expressions making addition associative, commutative,
and idempotent. Source: Nipkow and Traytel, "Unified decision procedures for regular
expression equivalence", ITP 2014, Section 4.1. -/
inductive ACIEquiv {α : Type*} : RegularExpression α → RegularExpression α → Prop
  | add_assoc (r s t : RegularExpression α) : ACIEquiv (r + (s + t)) ((r + s) + t)
  | add_comm (r s : RegularExpression α) : ACIEquiv (r + s) (s + r)
  | add_idem (r : RegularExpression α) : ACIEquiv (r + r) r
  | refl (r : RegularExpression α) : ACIEquiv r r
  | symm {r s : RegularExpression α} : ACIEquiv r s → ACIEquiv s r
  | trans {r s t : RegularExpression α} : ACIEquiv r s → ACIEquiv s t → ACIEquiv r t
  | add {r₁ r₂ s₁ s₂ : RegularExpression α} :
      ACIEquiv r₁ s₁ → ACIEquiv r₂ s₂ → ACIEquiv (r₁ + r₂) (s₁ + s₂)
  | mul {r₁ r₂ s₁ s₂ : RegularExpression α} :
      ACIEquiv r₁ s₁ → ACIEquiv r₂ s₂ → ACIEquiv (r₁ * r₂) (s₁ * s₂)
  | star {r s : RegularExpression α} : ACIEquiv r s → ACIEquiv r.star s.star

/-- **A regular expression has finitely many derivatives modulo ACI.** For every regular
expression `r`, the ACI classes of its derivatives by all words form a finite set.
The word derivative is `w.foldl RegularExpression.deriv r`: the empty word gives `r`, and
appending `a` gives `(w.foldl RegularExpression.deriv r).deriv a`. Decidable equality on
the alphabet is required by Mathlib's derivative; the alphabet need not be finite.

Source: T. Nipkow and D. Traytel, "Unified decision procedures for regular expression
equivalence", Interactive Theorem Proving (ITP 2014), Lecture Notes in Computer Science
8558, Springer, 2014, Section 4.1 (Brzozowski's finiteness theorem).
https://www21.in.tum.de/~nipkow/pubs/regex_equiv.pdf -/
theorem_wanted finite_derivatives_modulo_aci {α : Type*} [DecidableEq α]
    (r : RegularExpression α) :
    (Set.range fun w : List α ↦ Quot.mk ACIEquiv (w.foldl RegularExpression.deriv r)).Finite

end RegularExpression.DerivativesModuloACIWanted
