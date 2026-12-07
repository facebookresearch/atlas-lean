/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import MathlibExt.CategoryTheory.Tricategory.Whiskering.EndpointComposition

open CategoryTheory CategoryTheory.Bicategory CategoryTheory.Pseudofunctor
open CategoryTheory.TricategoryStruct CategoryTheory.TricategoryData
open scoped CategoryTheory.Bicategory Pseudofunctor.StrongTrans

namespace MathlibExtTest.Tricategory.EndpointComposition

universe x w v u

variable {T : Type u} [TricategoryData.{x, w, v, u} T] {A B C x₀ y z : T}
variable (ex : SpecifiedBiequivalence A x₀) (ey : SpecifiedBiequivalence B y)
  (ez : SpecifiedBiequivalence C z)

private abbrev source : ((x₀ ⟶ y) × (y ⟶ z)) ⥤ᵖ (A ⟶ C) :=
  ((((preComp ex.hom y).comp (postComp A ey.inv)).prodMap
      ((preComp ey.hom z).comp (postComp B ez.inv))).comp
    (TricategoryStruct.comp' (a := A) (b := B) (c := C)))

private abbrev target : ((x₀ ⟶ y) × (y ⟶ z)) ⥤ᵖ (A ⟶ C) :=
  (TricategoryStruct.comp' (a := x₀) (b := y) (c := z)).comp
    ((preComp ex.hom z).comp (postComp A ez.inv))

example : Bicategory.Equivalence (source ex ey ez) (target (y := y) ex ez) :=
  endpointCompositionEquiv ex ey ez

example : Σ E : Bicategory.Equivalence (source ex ey ez) (target (y := y) ex ez),
    ∀ (f : x₀ ⟶ y) (g : y ⟶ z), E.hom.app (f, g) ≅ endpointCompositionWord ex ey ez f g :=
  endpointCompositionConstruction ex ey ez

example :
    let E := endpointCompositionEquiv ex ey ez
    𝟙 (source ex ey ez) ⟶ E.hom ≫ E.inv :=
  (endpointCompositionEquiv ex ey ez).unit.hom

example :
    let E := endpointCompositionEquiv ex ey ez
    E.hom ≫ E.inv ⟶ 𝟙 (source ex ey ez) :=
  (endpointCompositionEquiv ex ey ez).unit.inv

example :
    let E := endpointCompositionEquiv ex ey ez
    E.inv ≫ E.hom ⟶ 𝟙 (target (y := y) ex ez) :=
  (endpointCompositionEquiv ex ey ez).counit.hom

example :
    let E := endpointCompositionEquiv ex ey ez
    𝟙 (target (y := y) ex ez) ⟶ E.inv ≫ E.hom :=
  (endpointCompositionEquiv ex ey ez).counit.inv

variable (f : x₀ ⟶ y) (g : y ⟶ z)

example :
    ((ex.hom ≫ f) ≫ ey.inv) ≫ ((ey.hom ≫ g) ≫ ez.inv) ⟶
      (ex.hom ≫ f) ≫ (g ≫ ez.inv) :=
  endpointCompositionPrefixWord ex ey ez f g

example :
    (endpointCompositionEquiv ex ey ez).hom.app (f, g) ⟶
      endpointCompositionWord ex ey ez f g :=
  (endpointCompositionWordIso ex ey ez f g).hom

example :
    endpointCompositionWord ex ey ez f g ⟶
      (endpointCompositionEquiv ex ey ez).hom.app (f, g) :=
  (endpointCompositionWordIso ex ey ez f g).inv

example :
    (CategoryTheory.Tricategory.Precomposition.preCompCompEquiv
      (d := z) ey.inv ey.hom).inv.app g ≅ assoc₂Inv ey.inv ey.hom g :=
  preCompCompEquivInvAppIso ey.inv ey.hom g

#print axioms CategoryTheory.TricategoryData.endpointCompositionEquiv
#print axioms CategoryTheory.TricategoryData.endpointCompositionWordIso

end MathlibExtTest.Tricategory.EndpointComposition
