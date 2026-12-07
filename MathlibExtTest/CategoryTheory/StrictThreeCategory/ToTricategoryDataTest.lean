/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

/-
Author: @toskua, Avocado
-/
module

import MathlibExt.CategoryTheory.StrictThreeCategory.ToTricategory.Data
import MathlibExtTest.CategoryTheory.StrictThreeCategory.EckmannHiltonTest

/-!
# `TricategoryData` focused client

Smallest meaningful consumer for the accepted `ToTricategory.Data` layer:
canonical `TricategoryData` synthesis on `AsTricategory C`, associator and both
unitor 2-cell orientations pinned through the named projection lemmas, and one
concrete associator value on the nontrivial `XorFixture`. No new
declarations or instances.
-/

namespace CategoryTheory.StrictThreeCategory.ToTricategoryDataTest

open CategoryTheory
open EckmannHiltonTest

-- Canonical `TricategoryData` synthesis on the weak wrapper.
-- Catches a missing or non-instance `dataTricategoryData`.
example (C : StrictThreeCategory) : TricategoryData (AsTricategory C) :=
  inferInstance

-- Associator 2-cell orientation pinned to equality-induced transport.
-- Catches an associator drift away from `C.oneAssoc`.
example (C : StrictThreeCategory) {a b c d : AsTricategory C}
    (f : a ⟶ b) (g : b ⟶ c) (h : c ⟶ d) :
    TricategoryData.assoc₂ f g h =
      C.castTwo rfl (C.oneAssoc f g h) (C.idTwo _) :=
  assoc_two_eq C f g h

-- Left-unitor 2-cell orientation.
-- Catches a left-unitor drift away from `C.oneIdLeft`.
example (C : StrictThreeCategory) {a b : AsTricategory C} (f : a ⟶ b) :
    TricategoryData.lUnit₂ f = C.castTwo rfl (C.oneIdLeft f) (C.idTwo _) :=
  lUnit_two_eq C f

-- Inverse left-unitor orientation.
-- Catches a swapped or non-inverse `lUnit₂Inv` projection.
example (C : StrictThreeCategory) {a b : AsTricategory C} (f : a ⟶ b) :
    TricategoryData.lUnit₂Inv f =
      C.castTwo rfl (C.oneIdLeft f).symm (C.idTwo _) :=
  lUnit_inv_two_eq C f

-- Right-unitor 2-cell orientation.
-- Catches a right-unitor drift away from `C.oneIdRight`.
example (C : StrictThreeCategory) {a b : AsTricategory C} (f : a ⟶ b) :
    TricategoryData.rUnit₂ f = C.castTwo rfl (C.oneIdRight f) (C.idTwo _) :=
  rUnit_two_eq C f

-- Inverse right-unitor orientation.
-- Catches a swapped or non-inverse `rUnit₂Inv` projection.
example (C : StrictThreeCategory) {a b : AsTricategory C} (f : a ⟶ b) :
    TricategoryData.rUnit₂Inv f =
      C.castTwo rfl (C.oneIdRight f).symm (C.idTwo _) :=
  rUnit_inv_two_eq C f

-- Concrete associator value on `XorFixture`: transported identity is `false`.
-- Catches a definitional change to the associator component.
example :
    TricategoryData.assoc₂ (B := AsTricategory XorFixture) (a := ()) (b := ())
        (c := ()) (d := ()) (() : XorFixture.One () ()) (() : XorFixture.One () ())
        (() : XorFixture.One () ()) =
      (false : XorFixture.Two (a := ()) (b := ()) (f := ()) (g := ())) :=
  rfl

end CategoryTheory.StrictThreeCategory.ToTricategoryDataTest
