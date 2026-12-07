/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import MathlibExt.CategoryTheory.Tricategory.Morphism.Equivalence.Inverse.Unit

open CategoryTheory CategoryTheory.Tricategory CategoryTheory.TricategoryStruct

noncomputable section
namespace MathlibExtTest.Tricategory.InverseUnit

universe xS wS vS uS xT wT vT uT

section EndpointWord

variable {S : Type uS} [TricategoryStruct.{xS, wS, vS, uS} S]
  {T : Type uT} [TricategoryStruct.{xT, wT, vT, uT} T]
  {G : GraphHom S T} (hG : IsUnderlyingGraphTriequivalenceCriterion G) (x : T)

example :
    let e := hG.chosenInverseGraphObjSpecified x
    hG.chosenInverseGraphEndpointWord x = (e.hom ≫ 𝟙 x) ≫ e.inv :=
  hG.chosenInverseGraphEndpointWord_eq x

end EndpointWord

section Unit

variable {S : Type uS} [TricategoryStruct.{xS, wS, vS, uS} S]
  {T : Type uT} [TricategoryData.{xT, wT, vT, uT} T]
  (FD : TrihomData S T) (hG : IsUnderlyingGraphTriequivalenceCriterion FD.toGraphHom)
  (x : T)

example : Bicategory.SpecifiedEquivalence (hG.chosenInverseGraphEndpointWord x)
    (𝟙 (FD.toGraphHom.obj (hG.chosenInverseGraphObj x))) :=
  hG.chosenInverseGraphWordToIdSpecified x

example (obj : T → S) (e : ∀ y, SpecifiedBiequivalence (FD.obj (obj y)) y)
    (hLocal : ∀ y z : T, (FD.homPf (obj y) (obj z)).IsBiequivalence) :
    Bicategory.Equivalence (𝟙 (obj x))
      (((inverseGraphOfChoices FD.toGraphHom obj e hLocal).homPf x x).obj (𝟙 x)) :=
  FD.inverseIotaOfChoices obj e hLocal x

example : Bicategory.Equivalence (𝟙 (hG.chosenInverseGraphObj x))
    ((hG.chosenInverseGraphHom.homPf x x).obj (𝟙 x)) :=
  FD.chosenInverseGraphIota hG x

example : (FD.chosenInverseGraphIota hG x).hom =
    (FD.chosenInverseGraphUnitSpecified hG x).hom :=
  FD.chosenInverseGraphIota_hom hG x

example : (FD.chosenInverseGraphIota hG x).unit =
    (FD.chosenInverseGraphUnitSpecified hG x).unit :=
  FD.chosenInverseGraphIota_unit hG x

example :
    let a := hG.chosenInverseGraphObj x
    (FD.homPf a a).map (FD.chosenInverseGraphUnitSpecified hG x).hom ≅
      (FD.chosenInverseGraphImageUnitSpecified hG x).hom :=
  FD.chosenInverseGraphUnitHomImageIso hG x

end Unit

#print axioms CategoryTheory.Tricategory.TrihomData.inverseIotaOfChoices
#print axioms CategoryTheory.Tricategory.TrihomData.chosenInverseGraphIota

end MathlibExtTest.Tricategory.InverseUnit
