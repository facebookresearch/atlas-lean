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

import MathlibExt.CategoryTheory.Tricategory.DoublyDegenerate.IdentityEndMonoidal
import Mathlib.CategoryTheory.Bicategory.End

/-!
# Doubly-degenerate identity-end monoidal bridge client test

Focused buildable client for the repaired canonical API in
`MathlibExt.CategoryTheory.Tricategory.DoublyDegenerate.IdentityEndMonoidal`.

Exercises the canonical endomorphism monoidal structures on `DD.End2` and
`IdEnd` under the formerly conflicting import combination, the exported
`endToId` monoidal instance, and the public unit/object/morphism tensor
projections with their documented orientations. Includes a typechecking client
of the free-equality helper `transportEnd_monoidal`, which protects the public
bridge against a dependent-elimination regression on the `DoublyDegenerate`
line projection.

Mathematical source: Cheng–Gurski §2.3 (doubly-degenerate tricategories have one
object and one 1-cell up to equality, so 2-endomorphisms read on the line or on
the identity). Strategy only; all Lean claims here are concrete API checks.

Regression value: guards the canonical-instance hygiene (`End2`/`IdEnd` both
elaborate their Mathlib `Bicategory.End` structures with no diamond), the
`endToId` monoidal bridge direction, the `HEq`/`cast` projection orientations
for unit, objects, and morphisms, and the free-equality transport helper. A
change that reintroduces a transported `MonoidalCategory` instance on `IdEnd`,
flips a projection orientation, or restricts `transportEnd_monoidal` to
`DD.id_eq_line` fails this file.

No braiding, subsingleton collapse, transported global monoidal instance, or
implementation-proof reproduction is claimed.
-/

namespace CategoryTheory.Tricategory.DoublyDegenerateIdentityEndMonoidalTest

open CategoryTheory
open CategoryTheory.Tricategory.DoublyDegenerate
open MonoidalCategory

universe x w v u

variable {B : Type u} [CategoryTheory.Tricategory.{x, w, v, u} B]
  [DD : CategoryTheory.Tricategory.DoublyDegenerate.{x, w, v, u} B]

section CanonicalInstances

-- Both carriers elaborate their canonical Mathlib `Bicategory.End` monoidal
-- structures in the same file; a reintroduced diamond breaks hygiene here.
example : MonoidalCategory DD.End2 :=
  inferInstance

example : MonoidalCategory (IdEnd (B := B)) :=
  inferInstance

example : Category DD.End2 :=
  inferInstance

example : Category (IdEnd (B := B)) :=
  inferInstance

end CanonicalInstances

section MonoidalBridge

-- The equality-induced `endToId` carries the exported monoidal instance
-- against the canonical structures.
example : (endToId (B := B)).Monoidal :=
  inferInstance

-- The free-equality helper is available for arbitrary 1-cell equalities, not
-- only `DD.id_eq_line`; this pins the path-induction design that avoids
-- dependent elimination on the `DoublyDegenerate` line projection.
example (f g : DD.pt ⟶ DD.pt) (h : f = g) :
    (transportEnd f g h).functor.Monoidal :=
  transportEnd_monoidal f g h

end MonoidalBridge

section Projections

-- Unit projection orientation: identity-end unit heterogeneously equals the
-- line-end unit.
example : HEq (𝟙_ (IdEnd (B := B)) : IdEnd (B := B)) (𝟙 DD.line : DD.End2) :=
  idEnd_tensorUnit_heq

-- Unit as an explicit cast through `idEnd_type_eq`.
example : (𝟙_ (IdEnd (B := B)) : IdEnd (B := B)) =
    cast idEnd_type_eq.symm (𝟙 DD.line : DD.End2) :=
  idEnd_tensorUnit_cast

-- Object-tensor projection orientation: identity-end tensor heterogeneously
-- equals the transported line-end tensor.
example (X Y : IdEnd (B := B)) :
    HEq (X ⊗ Y : IdEnd (B := B))
      ((endEquivIdEnd (B := B)).inverse.obj X ⊗
        (endEquivIdEnd (B := B)).inverse.obj Y : DD.End2) :=
  idEnd_tensorObj_heq X Y

-- Object tensor as an explicit cast through `idEnd_type_eq`.
example (X Y : IdEnd (B := B)) :
    (X ⊗ Y : IdEnd (B := B)) =
      cast idEnd_type_eq.symm
        ((cast idEnd_type_eq X) ⊗ (cast idEnd_type_eq Y) : DD.End2) :=
  idEnd_tensorObj_cast X Y

-- Morphism-tensor projection orientation: dependence of 3-cells on 2-cell
-- boundaries requires `HEq` rather than a cast.
example {W X Y Z : IdEnd (B := B)} (f : W ⟶ X) (g : Y ⟶ Z) :
    HEq (f ⊗ₘ g : W ⊗ Y ⟶ X ⊗ Z)
      ((endEquivIdEnd (B := B)).inverse.map f ⊗ₘ
        (endEquivIdEnd (B := B)).inverse.map g) :=
  idEnd_tensorHom_heq f g

end Projections

end CategoryTheory.Tricategory.DoublyDegenerateIdentityEndMonoidalTest
