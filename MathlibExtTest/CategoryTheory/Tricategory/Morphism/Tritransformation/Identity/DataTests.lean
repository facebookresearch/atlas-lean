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
import MathlibExt.CategoryTheory.Tricategory.Morphism.Tritransformation.Identity.Data

/-!
# Identity tritransformation data tests

Pins component formulas for arbitrary `TricategoryData` and `TrihomData`.
-/

namespace CategoryTheory.Tricategory

open Bicategory TricategoryData

universe x₁ w₁ v₁ u₁ x₂ w₂ v₂ u₂

variable {S : Type u₁} [TricategoryData.{x₁, w₁, v₁, u₁} S]
  {T : Type u₂} [TricategoryData.{x₂, w₂, v₂, u₂} T]
  (F : TrihomData S T) (a b : S) (f : a ⟶ b)

example : (TritransData.idOn F).app a = 𝟙 (F.obj a) :=
  TritransData.idOn_app F a

example : (TritransData.idOn F).thetaApp f = rUnit₂ (F.map₁ f) ≫ lUnit₂Inv (F.map₁ f) :=
  TritransData.idOn_thetaApp F f

end CategoryTheory.Tricategory
