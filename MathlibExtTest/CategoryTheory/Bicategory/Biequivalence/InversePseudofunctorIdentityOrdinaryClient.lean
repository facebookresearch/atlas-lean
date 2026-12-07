/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import MathlibExt.CategoryTheory.Bicategory.Biequivalence.Inverse.Counit.Identity

open CategoryTheory CategoryTheory.Bicategory CategoryTheory.Pseudofunctor
open CategoryTheory.Pseudofunctor.IsBiequivalence

noncomputable section
namespace MathlibExtTest.Bicategory.InversePseudofunctorIdentity

universe u₁ v₁ w₁ u₂ v₂ w₂

variable {B : Type u₁} [Bicategory.{w₁, v₁} B]
  {C : Type u₂} [Bicategory.{w₂, v₂} C] {F : B ⥤ᵖ C}
  (hF : F.IsBiequivalence) {c d k : C}

example : C ⥤ᵖ B := inversePseudofunctor hF

example : (inversePseudofunctor hF).toPrelaxFunctor = inversePrelax hF :=
  inversePseudofunctor_toPrelaxFunctor hF

example : (inversePseudofunctor hF).IsBiequivalence :=
  inversePseudofunctor_isBiequivalence hF

example (c : C) : (inversePseudofunctor hF).mapId c = inversePrelaxMapIdIso hF c :=
  inversePseudofunctor_mapId hF c

example (f : c ⟶ d) (g : d ⟶ k) :
    (inversePseudofunctor hF).mapComp f g = inversePrelaxMapCompIso hF f g :=
  inversePseudofunctor_mapComp hF f g

example (f : c ⟶ d) :
    F.map ((inversePrelax hF).map f) ≫ (objObjPreimageEquivalence hF d).hom ⟶
      (objObjPreimageEquivalence hF c).hom ≫ f :=
  (inverseCounitNaturalityIso hF f).hom

example (f : c ⟶ d) :
    (objObjPreimageEquivalence hF c).hom ≫ f ⟶
      F.map ((inversePrelax hF).map f) ≫ (objObjPreimageEquivalence hF d).hom :=
  (inverseCounitNaturalityIso hF f).inv

example (c : C) :
    (inverseCounitCompositeMapIdIso hF c).hom =
      F.map₂ (inversePrelaxMapIdIso hF c).hom ≫ (F.mapId (objPreimage hF c)).hom :=
  inverseCounitCompositeMapIdIso_hom hF c

example (c : C) :
    (inverseCounitNaturalityIso hF (𝟙 c)).hom ≫
        (objObjPreimageEquivalence hF c).hom ◁ ((Pseudofunctor.id C).mapId c).hom =
      ((inverseCounitCompositeMapIdIso hF c).hom ▷ (objObjPreimageEquivalence hF c).hom) ≫
        (λ_ (objObjPreimageEquivalence hF c).hom).hom ≫
        (ρ_ (objObjPreimageEquivalence hF c).hom).inv :=
  inverseCounitNaturalityIso_identity_field hF c

#print axioms CategoryTheory.Pseudofunctor.IsBiequivalence.inversePrelaxMapCompIso_associator
#print axioms CategoryTheory.Pseudofunctor.IsBiequivalence.inversePseudofunctor
#print axioms CategoryTheory.Pseudofunctor.IsBiequivalence.inverseCounitNaturalityIso_identity_field

end MathlibExtTest.Bicategory.InversePseudofunctorIdentity
