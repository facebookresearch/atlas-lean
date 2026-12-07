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

public import MathlibExt.CategoryTheory.Bicategory.Biequivalence.Inverse.Counit.Composition

/-!
# The chosen inverse counit strong transformation

The chosen object forward cells and five-stage naturality isomorphisms assemble into the
forward strong transformation from the inverse composite to the identity. The actual source
mapId/mapComp isomorphisms are preserved; no reverse comparison, equivalence, modification,
or triangle comparison is asserted.
-/

@[expose] public section

namespace CategoryTheory.Pseudofunctor.IsBiequivalence

open Bicategory

universe w₁ w₂ v₁ v₂ u₁ u₂

variable {B : Type u₁} [Bicategory.{w₁, v₁} B]
  {C : Type u₂} [Bicategory.{w₂, v₂} C]
  {F : B ⥤ᵖ C}

/-- The actual identity comparison of the composite pseudofunctor is the
prospective cap used in the counit identity proof.  This is an equality of the
whole isomorphisms, not only their hom components. -/
theorem inverseCounitCompositeMapIdIso_eq
    (hF : F.IsBiequivalence) (c : C) :
    ((inversePseudofunctor hF).comp F).mapId c =
      inverseCounitCompositeMapIdIso hF c :=
  rfl

/-- The actual compositor of the composite pseudofunctor is the prospective
source compositor used in the counit composition proof. -/
theorem inverseCounitSourceMapCompIso_eq
    (hF : F.IsBiequivalence) {c d k : C}
    (f : c ⟶ d) (g : d ⟶ k) :
    ((inversePseudofunctor hF).comp F).mapComp f g =
      inverseCounitSourceMapCompIso hF f g :=
  rfl

/-- The actual chosen counit comparison from the assembled inverse composite
to the identity pseudofunctor.  Every native StrongTrans field is supplied by
the corresponding checked prospective equation. -/
noncomputable def inverseCounitStrongTrans (hF : F.IsBiequivalence) :
    Pseudofunctor.StrongTrans
      ((inversePseudofunctor hF).comp F) (Pseudofunctor.id C) where
  app c := (objObjPreimageEquivalence hF c).hom
  naturality f := inverseCounitNaturalityIso hF f
  naturality_naturality η := by
    exact inverseCounitNaturalityIso_naturality hF η
  naturality_id c := by
    rw [inverseCounitCompositeMapIdIso_eq hF c]
    exact inverseCounitNaturalityIso_identity_field hF c
  naturality_comp f g := by
    rw [inverseCounitSourceMapCompIso_eq hF f g]
    exact inverseCounitNaturalityIso_comp_field hF f g

/-- The object component is the actual chosen equivalence forward cell. -/
@[simp]
theorem inverseCounitStrongTrans_app
    (hF : F.IsBiequivalence) (c : C) :
    (inverseCounitStrongTrans hF).app c =
      (objObjPreimageEquivalence hF c).hom :=
  rfl

/-- The whole naturality isomorphism is the actual five-stage chosen
comparison, not a reconstructed isomorphism. -/
@[simp]
theorem inverseCounitStrongTrans_naturality
    (hF : F.IsBiequivalence) {c d : C} (f : c ⟶ d) :
    (inverseCounitStrongTrans hF).naturality f =
      inverseCounitNaturalityIso hF f :=
  rfl

end CategoryTheory.Pseudofunctor.IsBiequivalence
