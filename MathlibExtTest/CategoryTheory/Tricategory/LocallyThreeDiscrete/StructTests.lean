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

import MathlibExt.CategoryTheory.Tricategory.LocallyThreeDiscrete.Struct

/-!
# Locally three-discrete tricategory-structure tests

Generic clients pin the universe levels, locally discrete homs, and the object and 2-cell actions
of horizontal composition.
-/

namespace CategoryTheory.LocallyThreeDiscrete.StructTests

open Bicategory

universe w v u

variable (B : Type u) [Bicategory.{w, v} B]

example : TricategoryStruct.{w, w, v, u} (LocallyThreeDiscrete B) :=
  inferInstance

example (a b : LocallyThreeDiscrete B) : Bicategory.{w, w} (a ⟶ b) :=
  inferInstance

example (a b : LocallyThreeDiscrete B) : Bicategory.IsLocallyDiscrete (a ⟶ b) :=
  inferInstance

example (a : LocallyThreeDiscrete B) :
    (TricategoryStruct.id' a).as = 𝟙 a.as :=
  LocallyThreeDiscrete.id_as a

example {a b c : LocallyThreeDiscrete B} (f : a ⟶ b) (g : b ⟶ c) :
    (TricategoryStruct.comp').obj (f, g) = .mk (f.as ≫ g.as) :=
  LocallyThreeDiscrete.comp_obj f g

example {a b c : LocallyThreeDiscrete B}
    {f f' : a ⟶ b} {g g' : b ⟶ c} (η : f ⟶ f') (θ : g ⟶ g') :
    ((TricategoryStruct.comp' (B := LocallyThreeDiscrete B)
      (a := a) (b := b) (c := c)).map
      (X := (f, g)) (Y := (f', g')) (η, θ)).as =
      (η.as ▷ g.as) ≫ (f'.as ◁ θ.as) :=
  LocallyThreeDiscrete.comp_map η θ

end CategoryTheory.LocallyThreeDiscrete.StructTests
