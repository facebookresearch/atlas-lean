/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import MathlibExt.CategoryTheory.Bicategory.Biequivalence.Inverse.Transport

open CategoryTheory CategoryTheory.Bicategory CategoryTheory.Pseudofunctor
open CategoryTheory.Pseudofunctor.IsBiequivalence

noncomputable section
namespace MathlibExtTest.Bicategory.InverseHomTransport

universe u₁ v₁ w₁ u₂ v₂ w₂

variable {B : Type u₁} [Bicategory.{w₁, v₁} B]
  {C : Type u₂} [Bicategory.{w₂, v₂} C] {F : B ⥤ᵖ C}
  (hF : F.IsBiequivalence) {c d k : C}

example (c : C) : Σ b : B, F.obj b ≌ c := objectPreimageData hF c

example (f : c ⟶ d) :
    (homTransport hF c d).obj f =
      (objObjPreimageEquivalence hF c).hom ≫ (f ≫ (objObjPreimageEquivalence hF d).inv) :=
  homTransport_obj hF c d f

example : PrelaxFunctor C B := inversePrelax hF

example (f : c ⟶ d) :
    F.map ((inversePrelax hF).map f) ≅ (homTransport hF c d).obj f :=
  inversePrelaxMapIso hF f

example (c : C) :
    (localMap hF c c).map (inversePrelaxMapIdIso hF c).hom =
      (inversePrelaxMapIdImageIso hF c).hom :=
  inversePrelaxMapIdIso_hom_map hF c

example (c : C) :
    (localMap hF c c).map (inversePrelaxMapIdIso hF c).inv =
      (inversePrelaxMapIdImageIso hF c).inv :=
  inversePrelaxMapIdIso_inv_map hF c

example (f : c ⟶ d) (g : d ⟶ k) :
    (localMap hF c k).map (inversePrelaxMapCompIso hF f g).hom =
      (inversePrelaxMapCompImageIso hF f g).hom :=
  inversePrelaxMapCompIso_hom_map hF f g

example (f : c ⟶ d) (g : d ⟶ k) :
    (localMap hF c k).map (inversePrelaxMapCompIso hF f g).inv =
      (inversePrelaxMapCompImageIso hF f g).inv :=
  inversePrelaxMapCompIso_inv_map hF f g

#print axioms CategoryTheory.Pseudofunctor.IsBiequivalence.inversePrelaxMapCompIso
#print axioms CategoryTheory.Pseudofunctor.IsBiequivalence.homTransportMapCompIso_associator

end MathlibExtTest.Bicategory.InverseHomTransport
