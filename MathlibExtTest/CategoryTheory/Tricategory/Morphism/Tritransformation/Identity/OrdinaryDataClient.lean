/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

import MathlibExt.CategoryTheory.Tricategory.Morphism.Tritransformation.Identity.Data

/-! # Importing identity tritransformation data

The identity construction works for arbitrary trihomomorphism data between independent
source and target tricategories. These examples use the selected hom-pseudofunctor equivalence
and its action at a 1-cell.
-/

namespace CategoryTheory.Tricategory

open Bicategory Pseudofunctor TricategoryStruct TricategoryData
open scoped Pseudofunctor.StrongTrans

universe x₁ w₁ v₁ u₁ x₂ w₂ v₂ u₂

variable {S : Type u₁} [TricategoryData.{x₁, w₁, v₁, u₁} S]
  {T : Type u₂} [TricategoryData.{x₂, w₂, v₂, u₂} T]
  (F : TrihomData S T)

example : TritransData F F := TritransData.idOn F

example (a : S) : (TritransData.idOn F).app a = 𝟙 (F.obj a) :=
  TritransData.idOn_app F a

example (a b : S) :
    (F.homPf a b).comp (postComp (F.obj a) (𝟙 (F.obj b))) ≌
      (F.homPf a b).comp (preComp (𝟙 (F.obj a)) (F.obj b)) :=
  (TritransData.idOn F).theta a b

example (a b : S) :
    (TritransData.idOn F).theta a b =
      Bicategory.Equivalence.trans
        (Pseudofunctor.equivPfWhiskerLeft (F.homPf a b)
          (TricategoryData.rightUnitor (a := F.obj a) (b := F.obj b)))
        (Bicategory.Equivalence.symm'
          (Pseudofunctor.equivPfWhiskerLeft (F.homPf a b)
            (TricategoryData.leftUnitor (a := F.obj a) (b := F.obj b)))) := rfl

example {a b : S} (f : a ⟶ b) :
    ((TritransData.idOn F).thetaEquiv f).hom = rUnit₂ (F.map₁ f) ≫ lUnit₂Inv (F.map₁ f) :=
  ((TritransData.idOn F).thetaEquiv_hom f).trans (TritransData.idOn_thetaApp F f)

end CategoryTheory.Tricategory
