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

import MathlibExt.CategoryTheory.StrictThreeCategory.IdentityEnd
import MathlibExtTest.CategoryTheory.StrictThreeCategory.EckmannHiltonTest

/-!
# Identity-end symmetric-category consumer test

Consumer checks for the accepted `IdentityEnd` symmetric-category API on
identity 1-cell 2-loops: categorical morphisms are 3-cells, tensor is strict
1-composition, and the braiding is the equality-induced Eckmann--Hilton iso,
proved symmetric. Generic variable clients pin the API shape on the canonical
`EndMonoidal` carrier; concrete `Bool` `XorFixture` clients establish
observability with distinct values and a nonidentity `true` 3-cell. No
subsingleton collapse is assumed.
-/

namespace CategoryTheory.StrictThreeCategory.IdentityEndTest

open CategoryTheory MonoidalCategory
open EckmannHiltonTest

-- Morphisms in the identity-end category are the expected 3-cells.
example (C : StrictThreeCategory) {a : C.Obj}
    (X Y : C.Two (C.idOne a) (C.idOne a)) :
    (X ⟶ Y) = C.Three X Y :=
  rfl

-- Canonical `Category` synthesis on the `EndMonoidal` carrier.
example (C : StrictThreeCategory) (a : C.Obj) :
    Category (identityEndCarrier C a) :=
  inferInstance

-- Canonical `MonoidalCategory` synthesis on the `EndMonoidal` carrier.
example (C : StrictThreeCategory) (a : C.Obj) :
    MonoidalCategory (identityEndCarrier C a) :=
  inferInstance

-- Canonical `BraidedCategory` synthesis on the `EndMonoidal` carrier.
example (C : StrictThreeCategory) (a : C.Obj) :
    BraidedCategory (identityEndCarrier C a) :=
  inferInstance

-- Canonical `SymmetricCategory` synthesis on the `EndMonoidal` carrier.
example (C : StrictThreeCategory) (a : C.Obj) :
    SymmetricCategory (identityEndCarrier C a) :=
  inferInstance

-- Tensor on objects computes as strict 1-composition of 2-loops.
example (C : StrictThreeCategory) {a : C.Obj}
    (X Y : identityEndCarrier C a) :
    X ⊗ Y = C.compTwoOne X Y :=
  rfl

-- Tensor on morphisms equals strict 1-composition via the canonical bridge.
-- Only this morphism-level equality is propositional.
example (C : StrictThreeCategory) {a : C.Obj}
    {X Y Z W : identityEndCarrier C a}
    (f : X ⟶ Y) (g : Z ⟶ W) :
    (f ⊗ₘ g) = C.compThreeOne f g :=
  identityEnd_tensorHom_eq_compThreeOne C a f g

-- The braiding is the equality-induced iso from generic Eckmann--Hilton commutativity.
example (C : StrictThreeCategory) {a : C.Obj}
    (X Y : identityEndCarrier C a) :
    identityEndBraiding C a X Y = eqToIso (C.eckmannHilton_comm X Y) :=
  rfl

example (C : StrictThreeCategory) {a : C.Obj}
    (X Y : identityEndCarrier C a) :
    (β_ X Y).hom = eqToHom (C.eckmannHilton_comm X Y) :=
  rfl

-- `SymmetricCategory.symmetry` elaborates on the identity-end instance.
example (C : StrictThreeCategory) {a : C.Obj}
    (X Y : identityEndCarrier C a) :
    (β_ X Y).hom ≫ (β_ Y X).hom = 𝟙 (X ⊗ Y) :=
  SymmetricCategory.symmetry X Y

-- Both braiding naturality orientations elaborate.
example (C : StrictThreeCategory) {a : C.Obj}
    (X : identityEndCarrier C a)
    {Y Z : identityEndCarrier C a} (f : Y ⟶ Z) :
    X ◁ f ≫ (β_ X Z).hom = (β_ X Y).hom ≫ f ▷ X :=
  BraidedCategory.braiding_naturality_right X f

example (C : StrictThreeCategory) {a : C.Obj}
    {X Y : identityEndCarrier C a} (f : X ⟶ Y)
    (Z : identityEndCarrier C a) :
    f ▷ Z ≫ (β_ Y Z).hom = (β_ X Z).hom ≫ Z ◁ f :=
  BraidedCategory.braiding_naturality_left f Z

-- Canonical tensor projection on objects is strict 1-composition.
example (C : StrictThreeCategory) {a : C.Obj}
    (X Y : identityEndCarrier C a) :
    identityEndTensor C a X Y = C.compTwoOne X Y :=
  rfl

-- Canonical tensor projection on morphisms is strict 1-composition.
example (C : StrictThreeCategory) {a : C.Obj}
    {X Y Z W : identityEndCarrier C a}
    (f : X ⟶ Y) (g : Z ⟶ W) :
    identityEndTensorMor C a f g = C.compThreeOne f g :=
  rfl

-- Canonical unit projection is the strict identity 2-cell.
example (C : StrictThreeCategory) {a : C.Obj} :
    identityEndUnit C a = C.idTwo (C.idOne a) :=
  rfl

-- Concrete canonical instances synthesize without local fallback.
example : Category (identityEndCarrier XorFixture ()) :=
  inferInstance

example : MonoidalCategory (identityEndCarrier XorFixture ()) :=
  inferInstance

-- Canonical braided/symmetric instances apply to the concrete carrier.
-- Explicit application pins `C`/`a`; `inferInstance` alone cannot unfold the
-- `EndMonoidal`/`idOne` projection to guess them.
example : BraidedCategory (identityEndCarrier XorFixture ()) :=
  identityEndBraided XorFixture ()

example : SymmetricCategory (identityEndCarrier XorFixture ()) :=
  identityEndSymmetric XorFixture ()

-- Concrete tensor on distinct objects: `false xor true = true`.
example :
    (false ⊗ true : identityEndCarrier XorFixture ()) = true :=
  rfl

example :
    XorFixture.compTwoOne (a := ()) (b := ()) (f := ()) (g := ()) (h := ())
      true false = true :=
  rfl

-- Concrete tensor projection on distinct objects.
example :
    identityEndTensor XorFixture () true false = true :=
  rfl

-- Concrete tensor on morphisms with nonidentity `true` 3-cell.
example :
    XorFixture.compThreeOne (a := ()) (b := ()) (f := ()) (g := ()) (h := ())
      (α := false) (β := false) (γ := false) (δ := false)
      (true : XorFixture.Three (a := ()) (b := ()) (f := ()) (g := ())
        false false)
      (false : XorFixture.Three (a := ()) (b := ()) (f := ()) (g := ())
        false false) = true :=
  rfl

-- Concrete tensor projection on morphisms with nonidentity `true` 3-cell.
-- Explicit `X/Y/Z/W` pin the implicit 2-loop boundaries so `⟶` elaborates.
example :
    identityEndTensorMor (C := XorFixture) (a := ())
        (X := (false : XorFixture.Two (a := ()) (b := ()) (f := ()) (g := ())))
        (Y := (false : XorFixture.Two (a := ()) (b := ()) (f := ()) (g := ())))
        (Z := (false : XorFixture.Two (a := ()) (b := ()) (f := ()) (g := ())))
        (W := (false : XorFixture.Two (a := ()) (b := ()) (f := ()) (g := ())))
      (true : XorFixture.Three (a := ()) (b := ()) (f := ()) (g := ())
        false false)
      (false : XorFixture.Three (a := ()) (b := ()) (f := ()) (g := ())
        false false) = true :=
  rfl

-- Concrete braiding is the equality-induced Eckmann--Hilton iso on distinct loops.
example :
    identityEndBraiding XorFixture () true false =
      eqToIso (XorFixture.eckmannHilton_comm true false) :=
  rfl

-- Concrete symmetry (commutativity) on distinct `Bool` loops.
example :
    XorFixture.compTwoOne (a := ()) (b := ()) (f := ()) (g := ()) (h := ())
      true false =
    XorFixture.compTwoOne (a := ()) (b := ()) (f := ()) (g := ()) (h := ())
      false true :=
  StrictThreeCategory.eckmannHilton_comm XorFixture (a := ()) true false

-- Concrete right whiskering commutation with nonidentity `true` 3-cell and
-- distinct whiskering object `true` versus `false` boundaries. The inferred
-- type is the right-naturality transport equation.
example :=
  identityEnd_whiskerRight_comm XorFixture () true false false
    (true : XorFixture.Three (a := ()) (b := ()) (f := ()) (g := ())
      false false)

-- Concrete left whiskering commutation with nonidentity `true` 3-cell and
-- distinct whiskering object `true` versus `false` boundaries. The inferred
-- type is the left-naturality transport equation.
example :=
  identityEnd_whiskerLeft_comm XorFixture () false false true
    (true : XorFixture.Three (a := ()) (b := ()) (f := ()) (g := ())
      false false)

-- The `Bool` 2-cell carrier over explicit boundaries is nontrivial.
example :
    Nontrivial
      (XorFixture.Two (a := ()) (b := ()) (f := ()) (g := ())) :=
  ⟨false, true, by show (false : Bool) ≠ true; decide⟩

-- The `Bool` 2-cell carrier over explicit boundaries is not a subsingleton.
example :
    ¬ Subsingleton
      (XorFixture.Two (a := ()) (b := ()) (f := ()) (g := ())) := by
  intro h
  have heq :
      (false : XorFixture.Two (a := ()) (b := ()) (f := ()) (g := ())) = true :=
    h.elim _ _
  have hne : (false : Bool) ≠ true := by decide
  exact absurd (show (false : Bool) = true from heq) hne

-- A `Bool` 3-cell carrier over explicit `false` boundaries is nontrivial.
example :
    Nontrivial
      (XorFixture.Three (a := ()) (b := ()) (f := ()) (g := ())
        false false) :=
  ⟨false, true, by show (false : Bool) ≠ true; decide⟩

-- A `Bool` 3-cell carrier over explicit `false` boundaries is not a subsingleton.
example :
    ¬ Subsingleton
      (XorFixture.Three (a := ()) (b := ()) (f := ()) (g := ())
        false false) := by
  intro h
  have heq :
      (false : XorFixture.Three (a := ()) (b := ()) (f := ()) (g := ())
        false false) = true :=
    h.elim _ _
  have hne : (false : Bool) ≠ true := by decide
  exact absurd (show (false : Bool) = true from heq) hne

end CategoryTheory.StrictThreeCategory.IdentityEndTest
