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

public import MathlibExt.CategoryTheory.Tricategory.Morphism.Tritransformation.Data
public import MathlibExt.CategoryTheory.Bicategory.Pseudofunctor.Equivalence.Whiskering

/-!
# Identity tritransformation — data layer

The data underlying the canonical identity tritransformation on an arbitrary trihomomorphism.
Its 1-cell components are identities and its comparison at `f` is
`rUnit₂ (F.map₁ f) ≫ lUnit₂Inv (F.map₁ f)`.
-/

@[expose] public section

namespace CategoryTheory

open Bicategory Pseudofunctor TricategoryStruct TricategoryData TricategoryCells

open scoped Pseudofunctor.StrongTrans

universe x₁ w₁ v₁ u₁ x₂ w₂ v₂ u₂

namespace Tricategory

section Data

variable {S : Type u₁} [TricategoryData.{x₁, w₁, v₁, u₁} S]
  {T : Type u₂} [TricategoryData.{x₂, w₂, v₂, u₂} T]

/-- The data of the identity transformation on an arbitrary trihomomorphism.
Its 1-cell components are identities and its comparison at `f` is canonically
`rUnit₂` followed by `lUnit₂Inv`. -/
def TritransData.idOn (F : TrihomData S T) : TritransData F F where
  app a := 𝟙 (F.obj a)
  theta a b :=
    Bicategory.Equivalence.trans
      (Pseudofunctor.equivPfWhiskerLeft (F.homPf a b)
        (TricategoryData.rightUnitor (a := F.obj a) (b := F.obj b)))
      (Bicategory.Equivalence.symm'
        (Pseudofunctor.equivPfWhiskerLeft (F.homPf a b)
          (TricategoryData.leftUnitor (a := F.obj a) (b := F.obj b))))

@[simp] lemma TritransData.idOn_app (F : TrihomData S T) (a : S) :
    (TritransData.idOn F).app a = 𝟙 (F.obj a) := rfl

@[simp] lemma TritransData.idOn_thetaApp (F : TrihomData S T)
    {a b : S} (f : a ⟶ b) :
    (TritransData.idOn F).thetaApp f =
      rUnit₂ (F.map₁ f) ≫ lUnit₂Inv (F.map₁ f) := rfl

end Data

end Tricategory

end CategoryTheory
