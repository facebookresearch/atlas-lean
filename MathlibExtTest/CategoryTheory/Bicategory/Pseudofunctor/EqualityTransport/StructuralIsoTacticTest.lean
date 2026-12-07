/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

import MathlibExt.CategoryTheory.Bicategory.Pseudofunctor.EqualityTransport.StructuralIsoTactic

/-!
# Minimal ordinary client of the structural equality-Iso tactic

Each goal below is a complete `IsEqualityTransport` statement about a chosen
structural isomorphism of a strict bicategory, discharged by
`equality_iso_structural` alone. The cases cover one branch each of the
tactic's structural vocabulary — reflexivity, both unitors, the associator,
chronological composition with a symmetric factor, and both whiskerings — so a
dropped branch or a changed endpoint convention is observable here. No goal is
weakened to object components, and no fallback proof is supplied.
-/

noncomputable section

namespace CategoryTheory.Tests.EqualityTransportStructuralIsoTacticTest

open Category Bicategory

universe u v w

variable {B : Type u} [Bicategory.{w, v} B] [Bicategory.Strict B]

example {a b : B} (f : a ⟶ b) : IsEqualityTransport (Iso.refl f) := by
  equality_iso_structural

example {a b : B} (f : a ⟶ b) : IsEqualityTransport (λ_ f) := by
  equality_iso_structural

example {a b : B} (f : a ⟶ b) : IsEqualityTransport (ρ_ f) := by
  equality_iso_structural

example {a b c d : B} (f : a ⟶ b) (g : b ⟶ c) (h : c ⟶ d) :
    IsEqualityTransport (α_ f g h) := by
  equality_iso_structural

example {a b : B} (f : a ⟶ b) : IsEqualityTransport ((λ_ f) ≪≫ (ρ_ f).symm) := by
  equality_iso_structural

example {a b c : B} (f : a ⟶ b) (g : b ⟶ c) :
    IsEqualityTransport (whiskerLeftIso f (ρ_ g)) := by
  equality_iso_structural

example {a b c : B} (f : a ⟶ b) (g : b ⟶ c) :
    IsEqualityTransport (whiskerRightIso (ρ_ f) g) := by
  equality_iso_structural

end CategoryTheory.Tests.EqualityTransportStructuralIsoTacticTest
