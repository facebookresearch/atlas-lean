/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

import MathlibExtTest.CategoryTheory.Adjunction.GenericZeroAdjunction
import MathlibExtTest.CategoryTheory.Adjunction.ZeroAdjunctionFixture

/-! The full pointed-function category on the one-point and two-point carriers. -/
set_option autoImplicit false
noncomputable section

open CategoryTheory
open ZeroAdjunctionFixture (PMap compose idAt unitAt counitAt zeroMap)

namespace FiniteTwoObjectZeroAdjunction

inductive Obj where
  | zero
  | two

def carrier : Obj → Type
  | .zero => Unit
  | .two => Bool

def point : (A : Obj) → carrier A
  | .zero => ()
  | .two => false

instance : Category.{0} Obj where
  Hom A B := PMap (point A) (point B)
  id A := idAt (point A)
  comp f g := compose f g
  id_comp := by
    intros
    apply Subtype.ext
    funext x
    rfl
  comp_id := by
    intros
    apply Subtype.ext
    funext x
    rfl
  assoc := by
    intros
    apply Subtype.ext
    funext x
    rfl

@[instance_reducible]
private def outgoing (B : Obj) : Unique (Obj.zero ⟶ B) where
  default := counitAt (point B)
  uniq f := by
    change PMap () (point B) at f
    change f = counitAt (point B)
    apply Subtype.ext
    funext z
    cases z
    exact f.property

@[instance_reducible]
private def incoming (A : Obj) : Unique (A ⟶ Obj.zero) where
  default := unitAt (point A)
  uniq f := by
    change PMap (point A) () at f
    change f = unitAt (point A)
    apply Subtype.ext
    funext x
    exact Subsingleton.elim _ _

private abbrev Z : Obj ⥤ Obj := (Functor.const Obj).obj Obj.zero

private def adj : Z ⊣ Z :=
  GenericZeroAdjunction.zeroAdjunction Obj.zero outgoing incoming

/-- The unit is the finite fixture's collapse map. -/
theorem unitReadback (A : Obj) : adj.unit.app A = unitAt (point A) :=
  GenericZeroAdjunction.unit_app Obj.zero outgoing incoming A

/-- The counit is the finite fixture's chosen-point map. -/
theorem counitReadback (B : Obj) : adj.counit.app B = counitAt (point B) :=
  GenericZeroAdjunction.counit_app Obj.zero outgoing incoming B

/-- The left triangle at `Bool` reads as the literal composite of pointed maps. -/
theorem leftTriangle :
    compose (zeroMap (unitAt false)) (counitAt ()) = idAt () := by
  have h : compose (zeroMap (adj.unit.app Obj.two)) (adj.counit.app Obj.zero) = idAt () :=
    adj.left_triangle_components Obj.two
  have hmaps := congrArg₂ (fun (f : PMap false ()) (g : PMap () ()) => compose (zeroMap f) g)
    (unitReadback Obj.two) (counitReadback Obj.zero)
  exact hmaps.symm.trans h

/-- The right triangle at `Bool` reads as the other literal composite of pointed maps. -/
theorem rightTriangle :
    compose (unitAt ()) (zeroMap (counitAt false)) = idAt () := by
  have h : compose (adj.unit.app Obj.zero) (zeroMap (adj.counit.app Obj.two)) = idAt () :=
    adj.right_triangle_components Obj.two
  have hmaps := congrArg₂ (fun (f : PMap () ()) (g : PMap () false) => compose f (zeroMap g))
    (unitReadback Obj.zero) (counitReadback Obj.two)
  exact hmaps.symm.trans h

private abbrev q : Obj.zero ⟶ Obj.zero := 𝟙 Obj.zero
private abbrev r : Obj.two ⟶ Obj.two := 𝟙 Obj.two

private def categoricalLeft : Z.obj Obj.zero ⟶ Obj.two :=
  (Z.map q ≫ adj.counit.app Obj.two) ≫ r

private def categoricalRight : Obj.zero ⟶ Z.obj Obj.two := q ≫ Z.map r

theorem leftMateReadback : categoricalLeft = ZeroAdjunctionFixture.leftMate :=
  congrArg (fun c : PMap () false => compose (compose (zeroMap q) c) r)
    (counitReadback Obj.two)

theorem rightMateReadback : categoricalRight = ZeroAdjunctionFixture.rightMate := rfl

/-- The ordinary Hom equivalence sends the categorical left composite to the right one. -/
theorem categoricalMates :
    adj.homEquiv Obj.zero Obj.two categoricalLeft = categoricalRight := by
  change compose (adj.unit.app Obj.zero) (zeroMap categoricalLeft) = categoricalRight
  have hunit := congrArg (fun u : PMap () () => compose u (zeroMap categoricalLeft))
    (unitReadback Obj.zero)
  have hr : idAt () = categoricalRight := by
    apply Subtype.ext
    funext z
    rfl
  exact hunit.trans (rightTriangle.trans hr)

/-- The inverse Hom equivalence returns the original categorical left composite. -/
theorem categoricalMates_symm :
    (adj.homEquiv Obj.zero Obj.two).symm categoricalRight = categoricalLeft :=
  (congrArg (adj.homEquiv Obj.zero Obj.two).symm categoricalMates.symm).trans
    ((adj.homEquiv Obj.zero Obj.two).left_inv categoricalLeft)

/-- The categorical and pointed-function routes agree on the existing left mate. -/
theorem distinguishedHomRoutes :
    adj.homEquiv Obj.zero Obj.two ZeroAdjunctionFixture.leftMate =
      ZeroAdjunctionFixture.zeroHomEquiv () false ZeroAdjunctionFixture.leftMate :=
  (congrArg (adj.homEquiv Obj.zero Obj.two) leftMateReadback.symm).trans
    (categoricalMates.trans (rightMateReadback.trans ZeroAdjunctionFixture.literalMates.symm))

theorem leftPrecomposition (f : Obj.two ⟶ Obj.two) :
    categoricalLeft ≫ f = ZeroAdjunctionFixture.leftTest f :=
  congrArg (fun m : PMap () false => compose m f) leftMateReadback

theorem rightPrecomposition (f : Obj.zero ⟶ Obj.two) :
    categoricalRight ≫ f = ZeroAdjunctionFixture.rightTest f :=
  congrArg (fun m : PMap () () => compose m f) rightMateReadback

end FiniteTwoObjectZeroAdjunction
