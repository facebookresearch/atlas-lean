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

import MathlibExt.CategoryTheory.StrictThreeCategory.ToTricategory.IdentityEnd
import MathlibExtTest.CategoryTheory.StrictThreeCategory.EckmannHiltonTest

/-!
# Strict-wrapper identity-end bridge consumer test

Focused client for the accepted `StrictThreeCategory.ToTricategory.IdentityEnd`
bridge: wrapper identity 1-cell, carrier, tensor on objects/morphisms, and
braiding orientation pinned to the accepted `homTwoCategory`. Generic variable
clients pin the projection-lemma shapes X8 needs; canonical
`Category`/`MonoidalCategory`/`BraidedCategory`/`SymmetricCategory` synthesis
is checked on `identityEndCarrier` without local fallback instances. The
monoidal tensor-morphism bridge is exercised propositionally through
`wrapper_monoidal_tensorHom_eq` and
`wrapper_identityEndTensorMor_eq_tensorHom`. One concrete `Bool` `XorFixture`
client establishes observability with a nonidentity `true` 3-cell. No full
`rfl`-lemma restatement.
-/

namespace CategoryTheory.StrictThreeCategory.ToTricategoryIdentityEndTest

open CategoryTheory
open EckmannHiltonTest
open MonoidalCategory

-- Wrapper identity 1-cell coincides with the strict identity.
-- Catches a `structId`/`TricategoryStruct.id'` drift away from `C.idOne`.
example (C : StrictThreeCategory) (a : AsTricategory C) :
    structId C a = C.idOne a :=
  wrapper_structId_eq C a

-- Wrapper carrier coincides with strict 2-loops on the identity.
-- Catches a carrier change that would break the X8 comparison transport.
example (C : StrictThreeCategory) (a : AsTricategory C) :
    wrapperIdentityEndCarrier C a = C.Two (C.idOne a) (C.idOne a) :=
  wrapper_carrier_eq C a

-- Strict tensor on objects is 1-composition of 2-loops.
-- Catches tensor/object confusion in the downstream monoidal comparison.
example (C : StrictThreeCategory) (a : AsTricategory C)
    (X Y : C.Two (C.idOne a) (C.idOne a)) :
    identityEndTensor C a X Y = C.compTwoOne X Y :=
  wrapper_tensorObj_eq C a X Y

-- Strict tensor on morphisms is 1-composition of 3-cells.
-- Catches a whiskering/composition swap in the tensor-hom projection.
example (C : StrictThreeCategory) (a : AsTricategory C)
    {X Y Z W : C.Two (C.idOne a) (C.idOne a)}
    (f : C.Three X Y) (g : C.Three Z W) :
    identityEndTensorMor C a f g = C.compThreeOne f g :=
  wrapper_tensorMor_eq C a f g

-- Braiding orientation is the Eckmann--Hilton iso, pinned to the accepted
-- `homTwoCategory` with no new instance.
-- Catches a swapped-argument or compatibility-category drift.
example (C : StrictThreeCategory) (a : AsTricategory C)
    (X Y : C.Two (C.idOne a) (C.idOne a)) :
    identityEndBraiding C a X Y =
      @eqToIso _ (homTwoCategory (C := C) (a := a) (b := a)
        (f := C.idOne a) (g := C.idOne a)) _ _ (C.eckmannHilton_comm X Y) :=
  wrapper_braiding_eq C a X Y

-- Canonical `Category` synthesis on the identity-end carrier in this combined
-- import closure, without local fallback instances.
example (C : StrictThreeCategory) (a : C.Obj) :
    Category (identityEndCarrier C a) :=
  inferInstance

-- Canonical `MonoidalCategory` synthesis on the identity-end carrier.
example (C : StrictThreeCategory) (a : C.Obj) :
    MonoidalCategory (identityEndCarrier C a) :=
  inferInstance

-- Canonical `BraidedCategory` synthesis on the identity-end carrier.
example (C : StrictThreeCategory) (a : C.Obj) :
    BraidedCategory (identityEndCarrier C a) :=
  inferInstance

-- Canonical `SymmetricCategory` synthesis on the identity-end carrier.
example (C : StrictThreeCategory) (a : C.Obj) :
    SymmetricCategory (identityEndCarrier C a) :=
  inferInstance

-- Monoidal tensor on morphisms equals strict 1-composition, propositionally.
-- This bridge is not definitional, so the accepted lemma is the proof.
example (C : StrictThreeCategory) (a : AsTricategory C)
    {W X Y Z : C.Two (C.idOne a) (C.idOne a)}
    (f : C.Three W X) (g : C.Three Y Z) :
    (identityEndMonoidalStruct C a).tensorHom f g = C.compThreeOne f g :=
  wrapper_monoidal_tensorHom_eq C a f g

-- Strict tensor projection equals the canonical monoidal tensor on morphisms.
example (C : StrictThreeCategory) (a : AsTricategory C)
    {X Y Z W : C.Two (C.idOne a) (C.idOne a)}
    (f : C.Three X Y) (g : C.Three Z W) :
    identityEndTensorMor C a f g =
      (identityEndMonoidalStruct C a).tensorHom f g :=
  wrapper_identityEndTensorMor_eq_tensorHom C a f g

-- Concrete tensor on morphisms with nonidentity `true` 3-cell:
-- `true xor false = true` through the wrapper projection. Explicit `X/Y/Z/W`
-- pin the implicit 2-loop boundaries so `⟶` elaborates.
example :
    identityEndTensorMor (C := XorFixture) (a := ())
        (X := (false : XorFixture.Two (a := ()) (b := ()) (f := ()) (g := ())))
        (Y := (false : XorFixture.Two (a := ()) (b := ()) (f := ()) (g := ())))
        (Z := (false : XorFixture.Two (a := ()) (b := ()) (f := ()) (g := ())))
        (W := (false : XorFixture.Two (a := ()) (b := ()) (f := ()) (g := ())))
      (true : XorFixture.Three (a := ()) (b := ()) (f := ()) (g := ())
        false false)
      (false : XorFixture.Three (a := ()) (b := ()) (f := ()) (g := ())
        false false) =
      (true : XorFixture.Three (a := ()) (b := ()) (f := ()) (g := ())
        false false) :=
  rfl

end CategoryTheory.StrictThreeCategory.ToTricategoryIdentityEndTest
