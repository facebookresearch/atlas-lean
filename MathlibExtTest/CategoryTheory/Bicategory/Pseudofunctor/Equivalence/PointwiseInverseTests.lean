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

public import MathlibExt.CategoryTheory.Bicategory.Pseudofunctor.Equivalence.PointwiseInverse
public import MathlibExt.CategoryTheory.Bicategory.Pseudofunctor.Equivalence.App
public import MathlibExt.CategoryTheory.Bicategory.Strictification.Comparison.Counit

/-!
# Public clients for pointwise inverse equivalences

This test module exercises the complete public pointwise-inverse API,
including every native StrongTrans field, both actual modification choices,
and both equivalence triangles. The strictification client detects accidental
replacement of the supplied raw counit.
-/

@[expose] public section

namespace MathlibExtTest.Bicategory.Pseudofunctor.PointwiseInverse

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

/-- Client 1: the complete chosen inverse StrongTrans. -/
def inverse_value_client : Q ⟶ P :=
  pointwiseInverse α e hom_eq

/-- Client 2: its object component is the supplied inverse. -/
theorem inverse_app_client (a : A) :
    (pointwiseInverse α e hom_eq).app a = (e a).inv :=
  pointwiseInverse_app α e hom_eq a

/-- Client 3: its whole naturality Iso is the chosen inverse mate. -/
theorem inverse_naturality_client {a b : A} (f : a ⟶ b) :
    (pointwiseInverse α e hom_eq).naturality f =
      pointwiseInverseNaturalityIso α e hom_eq f :=
  pointwiseInverse_naturality α e hom_eq f

/-- Client 4: the assembled arbitrary-two-cell field. -/
theorem inverse_two_cell_client {a b : A} {f g : a ⟶ b} (η : f ⟶ g) :
    Q.map₂ η ▷ (e b).inv ≫
        ((pointwiseInverse α e hom_eq).naturality g).hom =
      ((pointwiseInverse α e hom_eq).naturality f).hom ≫
        (e a).inv ◁ P.map₂ η :=
  (pointwiseInverse α e hom_eq).naturality_naturality η

/-- Client 5: the assembled identity field with both pseudofunctor caps. -/
theorem inverse_identity_client (a : A) :
    ((pointwiseInverse α e hom_eq).naturality (𝟙 a)).hom ≫
        (e a).inv ◁ (P.mapId a).hom =
      (Q.mapId a).hom ▷ (e a).inv ≫
        (λ_ (e a).inv).hom ≫ (ρ_ (e a).inv).inv :=
  (pointwiseInverse α e hom_eq).naturality_id a

/-- Client 6: the assembled composition field with both compositor caps. -/
theorem inverse_composition_client {a b c : A}
    (f : a ⟶ b) (g : b ⟶ c) :
    ((pointwiseInverse α e hom_eq).naturality (f ≫ g)).hom ≫
        (e a).inv ◁ (P.mapComp f g).hom =
      (Q.mapComp f g).hom ▷ (e c).inv ≫
        (α_ (Q.map f) (Q.map g) (e c).inv).hom ≫
        Q.map f ◁ ((pointwiseInverse α e hom_eq).naturality g).hom ≫
        (α_ (Q.map f) (e b).inv (P.map g)).inv ≫
        ((pointwiseInverse α e hom_eq).naturality f).hom ▷ P.map g ≫
        (α_ (e a).inv (P.map f) (P.map g)).hom :=
  (pointwiseInverse α e hom_eq).naturality_comp f g

/-- Client 7: the actual unit app Iso retains the supplied unit. -/
theorem unit_app_value_client (a : A) :
    pointwiseInverseUnitAppIso α e hom_eq a =
      (e a).unit ≪≫
        eqToIso (congrArg (fun z => z ≫ (e a).inv) (hom_eq a)) :=
  rfl

/-- Client 8: the whole unit modification. -/
def unit_modification_client :
    𝟙 P ≅ α ≫ pointwiseInverse α e hom_eq :=
  pointwiseInverseUnitModIso α e hom_eq

/-- Client 9: forward unit modification component. -/
theorem unit_hom_app_client (a : A) :
    (pointwiseInverseUnitModIso α e hom_eq).hom.as.app a =
      (pointwiseInverseUnitAppIso α e hom_eq a).hom :=
  pointwiseInverseUnitModIso_hom_app α e hom_eq a

/-- Client 10: inverse unit modification component. -/
theorem unit_inv_app_client (a : A) :
    (pointwiseInverseUnitModIso α e hom_eq).inv.as.app a =
      (pointwiseInverseUnitAppIso α e hom_eq a).inv :=
  pointwiseInverseUnitModIso_inv_app α e hom_eq a

/-- Client 11: the actual counit app Iso retains the supplied counit. -/
theorem counit_app_value_client (a : A) :
    pointwiseInverseCounitAppIso α e hom_eq a =
      eqToIso
          (congrArg (fun z => (e a).inv ≫ z) (hom_eq a)).symm ≪≫
        (e a).counit :=
  rfl

/-- Client 12: the whole counit modification. -/
def counit_modification_client :
    pointwiseInverse α e hom_eq ≫ α ≅ 𝟙 Q :=
  pointwiseInverseCounitModIso α e hom_eq

/-- Client 13: forward counit modification component. -/
theorem counit_hom_app_client (a : A) :
    (pointwiseInverseCounitModIso α e hom_eq).hom.as.app a =
      (pointwiseInverseCounitAppIso α e hom_eq a).hom :=
  pointwiseInverseCounitModIso_hom_app α e hom_eq a

/-- Client 14: inverse counit modification component. -/
theorem counit_inv_app_client (a : A) :
    (pointwiseInverseCounitModIso α e hom_eq).inv.as.app a =
      (pointwiseInverseCounitAppIso α e hom_eq a).inv :=
  pointwiseInverseCounitModIso_inv_app α e hom_eq a

/-- Client 15: the complete global bicategorical equivalence. -/
def equivalence_value_client : Bicategory.Equivalence P Q :=
  pointwiseEquivalence α e hom_eq

/-- Client 16: literal forward projection. -/
theorem equivalence_hom_client :
    (pointwiseEquivalence α e hom_eq).hom = α :=
  pointwiseEquivalence_hom α e hom_eq

/-- Client 17: literal inverse projection. -/
theorem equivalence_inv_client :
    (pointwiseEquivalence α e hom_eq).inv =
      pointwiseInverse α e hom_eq :=
  pointwiseEquivalence_inv α e hom_eq

/-- Client 18: literal actual unit projection. -/
theorem equivalence_unit_client :
    (pointwiseEquivalence α e hom_eq).unit =
      pointwiseInverseUnitModIso α e hom_eq :=
  pointwiseEquivalence_unit α e hom_eq

/-- Client 19: literal actual counit projection. -/
theorem equivalence_counit_client :
    (pointwiseEquivalence α e hom_eq).counit =
      pointwiseInverseCounitModIso α e hom_eq :=
  pointwiseEquivalence_counit α e hom_eq

/-- Client 20: native left triangle. -/
theorem equivalence_left_triangle_client :
    let E := pointwiseEquivalence α e hom_eq
    Bicategory.leftZigzagIso E.unit E.counit =
      λ_ E.hom ≪≫ (ρ_ E.hom).symm :=
  (pointwiseEquivalence α e hom_eq).left_triangle

/-- Client 21: native derived right triangle. -/
theorem equivalence_right_triangle_client :
    let E := pointwiseEquivalence α e hom_eq
    Bicategory.rightZigzagIso E.unit E.counit =
      ρ_ E.inv ≪≫ (λ_ E.inv).symm :=
  Bicategory.Equivalence.right_triangle
    (pointwiseEquivalence α e hom_eq)

/-- Client 22: objectwise evaluation recovers both supplied one-cells. -/
theorem app_equivalence_data_client (a : A) :
    let E := pointwiseEquivalence α e hom_eq
    (E.appEquiv a).hom = (e a).hom ∧
      (E.appEquiv a).inv = (e a).inv := by
  change α.app a = (e a).hom ∧ (e a).inv = (e a).inv
  exact ⟨(hom_eq a).symm, rfl⟩

section Strictification

open CategoryTheory.Bicategory.StrictificationHom

universe w v u

variable {C : Type u} [instC : Bicategory.{w, v} C]

local instance instS : Bicategory.{w, max u v} (Paths C) :=
  @stringBicategory C instC

/-- Client 23: the strictification comparison keeps the raw right-unitor
counit rather than replacing it by an adjointified choice. -/
theorem strictification_raw_counit_client (a : C) :
    let E := pointwiseEquivalence
      (@counitStrongTrans C instC)
      (fun a => Bicategory.Equivalence.id a)
      (fun a => (counitStrongTrans_app a).symm)
    E.counit.hom.as.app a = (ρ_ (𝟙 a)).hom := by
  let epsilon := @counitStrongTrans C instC
  let choices := fun b : C => Bicategory.Equivalence.id b
  let homEq := fun b : C => (@counitStrongTrans_app C instC b).symm
  let appCounit : 𝟙 a ≫ 𝟙 a ≅ 𝟙 a :=
    pointwiseInverseCounitAppIso epsilon choices homEq a
  have hProjection :
      (pointwiseEquivalence epsilon choices homEq).counit.hom.as.app a =
        appCounit.hom := rfl
  have hApp : appCounit = ρ_ (𝟙 a) := by
    let cap : 𝟙 a ≫ 𝟙 a ≅ 𝟙 a ≫ 𝟙 a :=
      (eqToIso (congrArg (fun z : a ⟶ a => 𝟙 a ≫ z) (homEq a))).symm
    have hCap : cap = Iso.refl (𝟙 a ≫ 𝟙 a) := rfl
    have hWord : appCounit = cap ≪≫ ρ_ (𝟙 a) := rfl
    exact hWord.trans
      ((congrArg (fun I => I ≪≫ ρ_ (𝟙 a)) hCap).trans (Iso.refl_trans _))
  change
    (pointwiseEquivalence epsilon choices homEq).counit.hom.as.app a =
      (ρ_ (𝟙 a)).hom
  exact hProjection.trans (congrArg Iso.hom hApp)

end Strictification

end MathlibExtTest.Bicategory.Pseudofunctor.PointwiseInverse
