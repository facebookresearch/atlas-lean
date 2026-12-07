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

import MathlibExt.CategoryTheory.Tricategory.LocallyThreeDiscrete.Data

/-!
# Locally three-discrete tricategory-data tests

These clients recover the exact universe-polymorphic `TricategoryData` instance and pin the
orientation and underlying components of its associator and unitors.
-/

namespace CategoryTheory.LocallyThreeDiscrete.DataTests

open Bicategory

universe w v u

variable (B : Type u) [Bicategory.{w, v} B]

example : TricategoryData.{w, w, v, u} (LocallyThreeDiscrete B) :=
  inferInstance

example {a b c d : LocallyThreeDiscrete B}
    (f : a ⟶ b) (g : b ⟶ c) (h : c ⟶ d) :
    TricategoryData.assoc₂ f g h =
      (α_ f.as g.as h.as).hom.toLoc :=
  LocallyThreeDiscrete.associator_hom_app f g h

example {a b c d : LocallyThreeDiscrete B}
    (f : a ⟶ b) (g : b ⟶ c) (h : c ⟶ d) :
    LocallyThreeDiscrete.associatorInverseComponent f g h =
      (α_ f.as g.as h.as).inv.toLoc :=
  LocallyThreeDiscrete.associator_inv_app f g h

example {a b : LocallyThreeDiscrete B} (f : a ⟶ b) :
    TricategoryData.lUnit₂ f = (λ_ f.as).hom.toLoc :=
  LocallyThreeDiscrete.leftUnitor_hom_app f

example {a b : LocallyThreeDiscrete B} (f : a ⟶ b) :
    TricategoryData.lUnit₂Inv f = (λ_ f.as).inv.toLoc :=
  LocallyThreeDiscrete.leftUnitor_inv_app f

example {a b : LocallyThreeDiscrete B} (f : a ⟶ b) :
    TricategoryData.rUnit₂ f = (ρ_ f.as).hom.toLoc :=
  LocallyThreeDiscrete.rightUnitor_hom_app f

example {a b : LocallyThreeDiscrete B} (f : a ⟶ b) :
    TricategoryData.rUnit₂Inv f = (ρ_ f.as).inv.toLoc :=
  LocallyThreeDiscrete.rightUnitor_inv_app f

end CategoryTheory.LocallyThreeDiscrete.DataTests
