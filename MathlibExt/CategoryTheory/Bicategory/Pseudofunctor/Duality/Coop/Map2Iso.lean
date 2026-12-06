/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

/-
Author: @toskua
-/
module

public import MathlibExt.CategoryTheory.Bicategory.Pseudofunctor.Duality.Coop
public import MathlibExt.CategoryTheory.Bicategory.Duality.Coop.Coherence

/-!
# Whole isomorphism mapping through the coop pseudofunctor

The complete iso is transported with its original hom and inverse. The
mapper is the existing coop pseudofunctor, whose map on two-cells is unchanged.
-/

@[expose] public section

namespace CategoryTheory

open Bicategory

universe wA vA uA wC vC uC

variable {A : Type uA} [Bicategory.{wA, vA} A]
variable {C : Type uC} [Bicategory.{wC, vC} C]

/-- Mapping the whole coop iso keeps both original map directions. -/
theorem Pseudofunctor.coop_map₂Iso_homIso (F : A ⥤ᵖ C)
    {a b : Coop A} {f g : a ⟶ b} (I : f ≅ g) :
    Coop.homIso (F.coop.map₂Iso I) = F.map₂Iso (Coop.homIso I) := by
  apply Iso.ext
  rfl

/-- A prelax map transports a whole iso along its actual endpoint equalities. -/
theorem PrelaxFunctor.map₂Iso_heq (F : PrelaxFunctor A C)
    {a b : A} {f F' g G' : a ⟶ b}
    (hf : f = F') (hg : g = G') {I : f ≅ g} {J : F' ≅ G'}
    (hI : HEq I J) : HEq (F.map₂Iso I) (F.map₂Iso J) := by
  cases hf
  cases hg
  cases hI
  rfl

end CategoryTheory
