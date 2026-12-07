/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

import MathlibExt.CategoryTheory.Bicategory.Pseudofunctor.Equivalence.PointwiseInverse
import MathlibExt.CategoryTheory.Bicategory.Pseudofunctor.Equivalence.App

/-!
# Ordinary clients of the pointwise inverse equivalence

These examples use the pointwise-inverse API through ordinary imports, so
they see exactly the exposed surface of
`MathlibExt.CategoryTheory.Bicategory.Pseudofunctor.Equivalence.PointwiseInverse`
rather than its module-internal view.

The clients exercise every public declaration of that file: both transported
naturality isomorphisms and their words, the chosen inverse strong
transformation with all four of its native fields, the unit and counit
component isomorphisms and the modifications they assemble, and the global
bicategorical equivalence together with its projections and both triangles.
The supplied pointwise data is never adjointified: each client states the
supplied inverse one-cell, unit, or counit on the right-hand side.

The closing example evaluates the assembled equivalence objectwise through
`Bicategory.Equivalence.appEquiv` and recovers the supplied one-cells, which
detects a replacement of the pointwise data by a reconstructed choice.
-/

set_option autoImplicit false

noncomputable section

namespace MathlibExtTest.Bicategory.Pseudofunctor.PointwiseInverseOrdinaryClient

open CategoryTheory Bicategory Pseudofunctor
open CategoryTheory.Pseudofunctor.StrongTrans
open scoped CategoryTheory.Pseudofunctor.StrongTrans

universe wA wB vA vB uA uB

variable {A : Type uA} [Bicategory.{wA, vA} A]
  {B : Type uB} [Bicategory.{wB, vB} B]
  {P Q : A ⥤ᵖ B}
  (α : P ⟶ Q)
  (e : ∀ a, P.obj a ≌ Q.obj a)
  (hom_eq : ∀ a, (e a).hom = α.app a)

section TransportedNaturality

/-- The transported forward naturality isomorphism has the supplied
pointwise equivalence homs as its horizontal edges. -/
example {a b : A} (f : a ⟶ b) :
    P.map f ≫ (e b).hom ≅ (e a).hom ≫ Q.map f :=
  pointwiseForwardNaturalityIso α e hom_eq f

/-- Its hom word is the original naturality hom between the two equality
transports, with no further normalization. -/
example {a b : A} (f : a ⟶ b) :
    (pointwiseForwardNaturalityIso α e hom_eq f).hom =
      (eqToIso (congrArg (fun z => P.map f ≫ z) (hom_eq b))).hom ≫
        (α.naturality f).hom ≫
        (eqToIso
          (congrArg (fun z => z ≫ Q.map f) (hom_eq a)).symm).hom :=
  pointwiseForwardNaturalityIso_hom α e hom_eq f

/-- The chosen inverse naturality isomorphism runs between the supplied
inverse one-cells. -/
example {a b : A} (f : a ⟶ b) :
    Q.map f ≫ (e b).inv ≅ (e a).inv ≫ P.map f :=
  pointwiseInverseNaturalityIso α e hom_eq f

/-- Its inverse is the native mate of the transported forward square, taken
along the adjunctions of the supplied pointwise equivalences. -/
example {a b : A} (f : a ⟶ b) :
    (pointwiseInverseNaturalityIso α e hom_eq f).inv =
      Bicategory.mateEquiv (e a).toAdjunction (e b).toAdjunction
        (pointwiseForwardNaturalityIso α e hom_eq f).hom :=
  pointwiseInverseNaturalityIso_inv α e hom_eq f

end TransportedNaturality

section ChosenInverse

/-- The chosen inverse strong transformation. -/
example : Q ⟶ P :=
  pointwiseInverse α e hom_eq

/-- Its object component is the supplied inverse one-cell. -/
example (a : A) :
    (pointwiseInverse α e hom_eq).app a = (e a).inv :=
  pointwiseInverse_app α e hom_eq a

/-- Its naturality field is the chosen inverse naturality isomorphism, as a
whole isomorphism rather than componentwise. -/
example {a b : A} (f : a ⟶ b) :
    (pointwiseInverse α e hom_eq).naturality f =
      pointwiseInverseNaturalityIso α e hom_eq f :=
  pointwiseInverse_naturality α e hom_eq f

/-- Native field: naturality in an arbitrary two-cell. -/
example {a b : A} {f g : a ⟶ b} (η : f ⟶ g) :
    Q.map₂ η ▷ (e b).inv ≫
        ((pointwiseInverse α e hom_eq).naturality g).hom =
      ((pointwiseInverse α e hom_eq).naturality f).hom ≫
        (e a).inv ◁ P.map₂ η :=
  (pointwiseInverse α e hom_eq).naturality_naturality η

/-- Native field: compatibility with both pseudofunctor identity
constraints. -/
example (a : A) :
    ((pointwiseInverse α e hom_eq).naturality (𝟙 a)).hom ≫
        (e a).inv ◁ (P.mapId a).hom =
      (Q.mapId a).hom ▷ (e a).inv ≫
        (λ_ (e a).inv).hom ≫ (ρ_ (e a).inv).inv :=
  (pointwiseInverse α e hom_eq).naturality_id a

/-- Native field: compatibility with both pseudofunctor compositors. -/
example {a b c : A} (f : a ⟶ b) (g : b ⟶ c) :
    ((pointwiseInverse α e hom_eq).naturality (f ≫ g)).hom ≫
        (e a).inv ◁ (P.mapComp f g).hom =
      (Q.mapComp f g).hom ▷ (e c).inv ≫
        (α_ (Q.map f) (Q.map g) (e c).inv).hom ≫
        Q.map f ◁ ((pointwiseInverse α e hom_eq).naturality g).hom ≫
        (α_ (Q.map f) (e b).inv (P.map g)).inv ≫
        ((pointwiseInverse α e hom_eq).naturality f).hom ▷ P.map g ≫
        (α_ (e a).inv (P.map f) (P.map g)).hom :=
  (pointwiseInverse α e hom_eq).naturality_comp f g

end ChosenInverse

section Unit

/-- The pointwise unit isomorphism of the assembled data. -/
example (a : A) :
    𝟙 (P.obj a) ≅ α.app a ≫ (e a).inv :=
  pointwiseInverseUnitAppIso α e hom_eq a

/-- It is the supplied unit followed only by the equality transport of the
forward one-cell, with no adjointification. -/
example (a : A) :
    pointwiseInverseUnitAppIso α e hom_eq a =
      (e a).unit ≪≫
        eqToIso (congrArg (fun z => z ≫ (e a).inv) (hom_eq a)) :=
  rfl

/-- The unit modification of the assembled equivalence. -/
example :
    𝟙 P ≅ α ≫ pointwiseInverse α e hom_eq :=
  pointwiseInverseUnitModIso α e hom_eq

/-- Its forward component at an object is the pointwise unit hom. -/
example (a : A) :
    (pointwiseInverseUnitModIso α e hom_eq).hom.as.app a =
      (pointwiseInverseUnitAppIso α e hom_eq a).hom :=
  pointwiseInverseUnitModIso_hom_app α e hom_eq a

/-- Its backward component at an object is the pointwise unit inv. -/
example (a : A) :
    (pointwiseInverseUnitModIso α e hom_eq).inv.as.app a =
      (pointwiseInverseUnitAppIso α e hom_eq a).inv :=
  pointwiseInverseUnitModIso_inv_app α e hom_eq a

end Unit

section Counit

/-- The pointwise counit isomorphism of the assembled data. -/
example (a : A) :
    (e a).inv ≫ α.app a ≅ 𝟙 (Q.obj a) :=
  pointwiseInverseCounitAppIso α e hom_eq a

/-- It is the equality transport of the forward one-cell followed only by
the supplied counit, with no adjointification. -/
example (a : A) :
    pointwiseInverseCounitAppIso α e hom_eq a =
      eqToIso
          (congrArg (fun z => (e a).inv ≫ z) (hom_eq a)).symm ≪≫
        (e a).counit :=
  rfl

/-- The counit modification of the assembled equivalence. -/
example :
    pointwiseInverse α e hom_eq ≫ α ≅ 𝟙 Q :=
  pointwiseInverseCounitModIso α e hom_eq

/-- Its forward component at an object is the pointwise counit hom. -/
example (a : A) :
    (pointwiseInverseCounitModIso α e hom_eq).hom.as.app a =
      (pointwiseInverseCounitAppIso α e hom_eq a).hom :=
  pointwiseInverseCounitModIso_hom_app α e hom_eq a

/-- Its backward component at an object is the pointwise counit inv. -/
example (a : A) :
    (pointwiseInverseCounitModIso α e hom_eq).inv.as.app a =
      (pointwiseInverseCounitAppIso α e hom_eq a).inv :=
  pointwiseInverseCounitModIso_inv_app α e hom_eq a

end Counit

section GlobalEquivalence

/-- The assembled bicategorical equivalence of pseudofunctors. -/
example : Bicategory.Equivalence P Q :=
  pointwiseEquivalence α e hom_eq

/-- Its forward one-cell is the supplied strong transformation itself. -/
example :
    (pointwiseEquivalence α e hom_eq).hom = α :=
  pointwiseEquivalence_hom α e hom_eq

/-- Its inverse one-cell is the chosen pointwise inverse. -/
example :
    (pointwiseEquivalence α e hom_eq).inv =
      pointwiseInverse α e hom_eq :=
  pointwiseEquivalence_inv α e hom_eq

/-- Its unit is the assembled pointwise unit modification. -/
example :
    (pointwiseEquivalence α e hom_eq).unit =
      pointwiseInverseUnitModIso α e hom_eq :=
  pointwiseEquivalence_unit α e hom_eq

/-- Its counit is the assembled pointwise counit modification. -/
example :
    (pointwiseEquivalence α e hom_eq).counit =
      pointwiseInverseCounitModIso α e hom_eq :=
  pointwiseEquivalence_counit α e hom_eq

/-- Reading the inverse one-cell objectwise through the projections returns
the supplied inverse, with no intervening choice. -/
example (a : A) :
    (pointwiseEquivalence α e hom_eq).inv.app a = (e a).inv :=
  pointwiseInverse_app α e hom_eq a

/-- The native left triangle of the assembled equivalence. -/
example :
    Bicategory.leftZigzagIso
        (pointwiseEquivalence α e hom_eq).unit
        (pointwiseEquivalence α e hom_eq).counit =
      λ_ (pointwiseEquivalence α e hom_eq).hom ≪≫
        (ρ_ (pointwiseEquivalence α e hom_eq).hom).symm :=
  (pointwiseEquivalence α e hom_eq).left_triangle

/-- The derived right triangle, obtained from the equivalence record rather
than reproved pointwise. -/
example :
    Bicategory.rightZigzagIso
        (pointwiseEquivalence α e hom_eq).unit
        (pointwiseEquivalence α e hom_eq).counit =
      ρ_ (pointwiseEquivalence α e hom_eq).inv ≪≫
        (λ_ (pointwiseEquivalence α e hom_eq).inv).symm :=
  Bicategory.Equivalence.right_triangle
    (pointwiseEquivalence α e hom_eq)

/-- Objectwise evaluation of the assembled equivalence returns both supplied
one-cells: the forward component of the transformation and the supplied
inverse. -/
example (a : A) :
    ((pointwiseEquivalence α e hom_eq).appEquiv a).hom = (e a).hom ∧
      ((pointwiseEquivalence α e hom_eq).appEquiv a).inv = (e a).inv := by
  change α.app a = (e a).hom ∧ (e a).inv = (e a).inv
  exact ⟨(hom_eq a).symm, rfl⟩

end GlobalEquivalence

section Readback

-- Axiom readback of the four assembled entry points, through the ordinary
-- import view of the file.
#print axioms CategoryTheory.Pseudofunctor.StrongTrans.pointwiseInverse
#print axioms CategoryTheory.Pseudofunctor.StrongTrans.pointwiseInverseUnitModIso
#print axioms CategoryTheory.Pseudofunctor.StrongTrans.pointwiseInverseCounitModIso
#print axioms CategoryTheory.Pseudofunctor.StrongTrans.pointwiseEquivalence

end Readback

end MathlibExtTest.Bicategory.Pseudofunctor.PointwiseInverseOrdinaryClient

end
