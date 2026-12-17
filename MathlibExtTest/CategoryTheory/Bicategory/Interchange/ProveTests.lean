/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

/-
Author : @toskua, Avocado
-/
module

import MathlibExt.CategoryTheory.Bicategory.Interchange.Prove
/-!
# Focused regressions for `Interchange.Prove`

This module is a bounded proof-emission regression suite for the
`interchange` and `interchange_transport` tactics implemented in
`MathlibExt.CategoryTheory.Bicategory.Interchange.Prove`.  It pins:

* ordinary two-strand whisker exchange,
* pinned-endpoint `⊗≫` chains,
* inverse-pair cancellation after bubbling (Iso and `map₂` variants),
* transport-aware collection (endpoint `eqToHom` probe),
* a negative control that same-strand endomorphisms do not commute.

It imports only the `Prove` module and contains no `sorry`.  All positive
gates are closed by `interchange`; the transport gate is the exact direct
probe `eqToHom h ≫ η = η` where ordinary census refuses (2 vs 1) while
`interchange_transport` closes the exact original goal with no
normalization, requiring no transposition search.
-/

namespace CategoryTheory.Interchange.ProveTests

open CategoryTheory Bicategory CategoryTheory.Interchange

universe w v u
universe w₁ v₁ u₁ w₂ v₂ u₂

variable {B : Type u} [Bicategory.{w, v} B]

/-- Canonical two-strand whisker exchange: `f ◁ θ` and `η ▷ i` commute. -/
theorem twoStrand_exchange {a b c : B} {f g : a ⟶ b} {h i : b ⟶ c}
    (η : f ⟶ g) (θ : h ⟶ i) :
    f ◁ θ ≫ η ▷ i = η ▷ h ≫ g ◁ θ := by
  interchange

/-- Pinned-endpoint `⊗≫` chain: identities at both ends around the same
two generators.  The `⊗≫` normal form is bridged by coherence alone. -/
theorem pinnedEndpoints_exchange {a b c : B} {f g : a ⟶ b} {h i : b ⟶ c}
    (η : f ⟶ g) (θ : h ⟶ i) :
    𝟙 (f ≫ h) ⊗≫ f ◁ θ ⊗≫ η ▷ i ⊗≫ 𝟙 (g ≫ i) = η ▷ h ≫ g ◁ θ := by
  interchange

/-- Iso inverse pair separated by a disjoint layer: `e.hom` and `e.inv`
must be bubbled past `θ` before `cancel_block` can delete them. -/
theorem isoInv_bubbleCancel {a b c : B} {f g : a ⟶ b} {h h' : b ⟶ c}
    (e : f ≅ g) (θ : h ⟶ h') :
    e.hom ▷ h ≫ g ◁ θ ≫ e.inv ▷ h' = f ◁ θ := by
  interchange

section Map₂Gate

variable {C : Type u₁} [Bicategory.{w₁, v₁} C]
variable {D : Type u₂} [Bicategory.{w₂, v₂} D]

/-- `PrelaxFunctor.map₂` inverse pair separated by a disjoint layer:
`F.map₂ e.hom` and `F.map₂ e.inv` are not `Iso.hom`/`Iso.inv` but are
recognized via `map₂_inv_pair` and must be bubbled together. -/
theorem map2_bubbleCancel (F : PrelaxFunctor C D)
    {a b : C} {s t : a ⟶ b} (e : s ≅ t)
    {c : D} {k k' : F.obj b ⟶ c} (θ : k ⟶ k') :
    F.map₂ e.hom ▷ k ≫ F.map t ◁ θ ≫ F.map₂ e.inv ▷ k' = F.map s ◁ θ := by
  interchange

end Map₂Gate

/-- Transport-aware probe: endpoint `eqToHom` transport obscures generator
census.  Ordinary `interchange` sees `2` vs `1` generators and refuses;
`interchange_transport` ignores the transport for search and closes the exact
original goal, requiring no transposition search. -/
example {a b : B} {f g : a ⟶ b} (η : f ⟶ g) (h : f = f) :
    eqToHom h ≫ η = η := by
  fail_if_success interchange
  interchange_transport

-- Negative control: two endomorphism 2-cells on the same strand do not
-- commute in general.  This pins the current error message.
/--
error: interchange: the two sides are not equal up to interchange (no sequence of disjoint adjacent transpositions relates the two generator orders)
-/
#guard_msgs in
example {a b : B} {f : a ⟶ b} (η θ : f ⟶ f) :
    η ≫ θ = θ ≫ η := by
  interchange

end CategoryTheory.Interchange.ProveTests
