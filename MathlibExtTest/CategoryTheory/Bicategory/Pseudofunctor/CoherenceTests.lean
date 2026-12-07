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

public import MathlibExt.CategoryTheory.Bicategory.Pseudofunctor.Coherence.Unit
public import MathlibExt.CategoryTheory.Bicategory.Pseudofunctor.Coherence.Pentagon

/-!
# Public clients for pseudofunctor composition coherence

The unit clients use nine independent universe parameters and lock the
full modification type, source association, both cap words, whole point
comparison, and reverse boundary transport. The pentagon clients use
fifteen independent parameters and lock the full modification type,
source and target words, and pointwise composition through both boundary
transports and the actual left unitor.

The target identity composite is retained until its unitor is applied.
These clients do not assume Data projection equalities, strict target
bicategories, or outer naturality laws.
-/

@[expose] public section

namespace CategoryTheory.Pseudofunctor.BicatNativeCoherenceTests.Unit

open Bicategory
open scoped CategoryTheory.Pseudofunctor.StrongTrans

universe wA wB wC vA vB vC uA uB uC

variable {A : Type uA} [instA : Bicategory.{wA, vA} A]
variable {B : Type uB} [instB : Bicategory.{wB, vB} B]
variable {C : Type uC} [instC : Bicategory.{wC, vC} C]

/-- Nine-level client: the unit API supplies a full ModIso from source to id,
not just an Iso between its object components. -/
def fullIso (F : A ⥤ᵖ B) (G : B ⥤ᵖ C) :
    @Iso
      (@StrongTrans A instA C instC (F.comp G) (F.comp G))
      (@StrongTrans.homCategory A instA C instC (F.comp G) (F.comp G))
      (@BicatUnit.source A instA B instB C instC F G)
      (@StrongTrans.id A instA C instC (F.comp G)) :=
  @BicatUnit.modIso A instA B instB C instC F G

/-- Lock the literal source parentheses and both mapped identity one-cells. -/
theorem source_shape (F : A ⥤ᵖ B) (G : B ⥤ᵖ C) (a : A) :
    @StrongTrans.app A instA C instC (F.comp G) (F.comp G)
        (@BicatUnit.source A instA B instB C instC F G) a =
      (G.map (𝟙 (F.obj a)) ≫ 𝟙 (G.obj (F.obj a))) ≫
        (𝟙 (G.obj (F.obj a)) ≫
          (((@Pseudofunctor.id B instB).comp G).map (𝟙 (F.obj a)) ≫
            𝟙 (G.obj (F.obj a)))) :=
  @BicatUnit.source_app A instA B instB C instC F G a

/-- Lock the full public hom word, including G.mapId and H.mapId. -/
theorem hom_word (F : A ⥤ᵖ B) (G : B ⥤ᵖ C) (a : A) :
    (let H : B ⥤ᵖ C := (@Pseudofunctor.id B instB).comp G
     let x : C := G.obj (F.obj a)
     let D := @Quiver.Hom C instC.toCategoryStruct.toQuiver x x
     let HC : Category.{wC} D := instC.homCategory x x
     let i : D := @CategoryStruct.id C instC.toCategoryStruct x
     let m : D := G.map (@CategoryStruct.id B instB.toCategoryStruct (F.obj a))
     let n : D := H.map (@CategoryStruct.id B instB.toCategoryStruct (F.obj a))
     let W : D := (m ≫ i) ≫ (i ≫ (n ≫ i))
     @Iso.hom D HC W i (@BicatUnit.pointIso A instA B instB C instC F G a)) =
      (let H : B ⥤ᵖ C := (@Pseudofunctor.id B instB).comp G
       let x : C := G.obj (F.obj a)
       let i : x ⟶ x := @CategoryStruct.id C instC.toCategoryStruct x
       let n : x ⟶ x := H.map (@CategoryStruct.id B instB.toCategoryStruct (F.obj a))
       (((G.mapId (F.obj a)).hom ▷ i ≫ (λ_ i).hom) ▷ (i ≫ (n ≫ i))) ≫
         (i ◁ ((𝟙 i ▷ (n ≫ i)) ≫
           (i ◁ ((H.mapId (F.obj a)).hom ▷ i ≫ (λ_ i).hom)))) ≫
         (i ◁ (λ_ i).hom) ≫ (λ_ i).hom) :=
  @BicatUnit.pointIso_hom A instA B instB C instC F G a

/-- Lock the inverse cap order and its left-associated outer composition. -/
theorem inv_word (F : A ⥤ᵖ B) (G : B ⥤ᵖ C) (a : A) :
    (let H : B ⥤ᵖ C := (@Pseudofunctor.id B instB).comp G
     let x : C := G.obj (F.obj a)
     let D := @Quiver.Hom C instC.toCategoryStruct.toQuiver x x
     let HC : Category.{wC} D := instC.homCategory x x
     let i : D := @CategoryStruct.id C instC.toCategoryStruct x
     let m : D := G.map (@CategoryStruct.id B instB.toCategoryStruct (F.obj a))
     let n : D := H.map (@CategoryStruct.id B instB.toCategoryStruct (F.obj a))
     let W : D := (m ≫ i) ≫ (i ≫ (n ≫ i))
     @Iso.inv D HC W i (@BicatUnit.pointIso A instA B instB C instC F G a)) =
      (let H : B ⥤ᵖ C := (@Pseudofunctor.id B instB).comp G
       let x : C := G.obj (F.obj a)
       let i : x ⟶ x := @CategoryStruct.id C instC.toCategoryStruct x
       let n : x ⟶ x := H.map (@CategoryStruct.id B instB.toCategoryStruct (F.obj a))
       (((λ_ i).inv ≫ (i ◁ (λ_ i).inv)) ≫
         (i ◁ ((i ◁ ((λ_ i).inv ≫ (H.mapId (F.obj a)).inv ▷ i)) ≫
           (𝟙 i ▷ (n ≫ i))))) ≫
         (((λ_ i).inv ≫ (G.mapId (F.obj a)).inv ▷ i) ▷ (i ≫ (n ≫ i)))) :=
  @BicatUnit.pointIso_inv A instA B instB C instC F G a

/-- Consume the whole point equality with the forward source_app transport. -/
theorem whole_point_eq (F : A ⥤ᵖ B) (G : B ⥤ᵖ C) (a : A) :
    let T : A ⥤ᵖ C := F.comp G
    let S := @BicatUnit.source A instA B instB C instC F G
    let idT := @StrongTrans.id A instA C instC T
    let H : B ⥤ᵖ C := (@Pseudofunctor.id B instB).comp G
    let x : C := G.obj (F.obj a)
    let D := @Quiver.Hom C instC.toCategoryStruct.toQuiver x x
    let HC : Category.{wC} D := instC.homCategory x x
    let i : D := @CategoryStruct.id C instC.toCategoryStruct x
    let m : D := G.map (@CategoryStruct.id B instB.toCategoryStruct (F.obj a))
    let n : D := H.map (@CategoryStruct.id B instB.toCategoryStruct (F.obj a))
    let W : D := (m ≫ i) ≫ (i ≫ (n ≫ i))
    let s : D := @StrongTrans.app A instA C instC T T S a
    @modIsoApp A instA C instC T T S idT
        (@BicatUnit.modIso A instA B instB C instC F G) a =
      @Iso.trans D HC s W i
        (@eqToIso D HC s W (@BicatUnit.source_app A instA B instB C instC F G a))
        (@BicatUnit.pointIso A instA B instB C instC F G a) :=
  @BicatUnit.modIsoApp_eq_pointIso A instA B instB C instC F G a

/-- Positive composition client: the inverse source boundary transport moves
the actual point evaluation back to the literal cap Iso. -/
theorem reverse_transport (F : A ⥤ᵖ B) (G : B ⥤ᵖ C) (a : A) :
    let T : A ⥤ᵖ C := F.comp G
    let S := @BicatUnit.source A instA B instB C instC F G
    let idT := @StrongTrans.id A instA C instC T
    let H : B ⥤ᵖ C := (@Pseudofunctor.id B instB).comp G
    let x : C := G.obj (F.obj a)
    let D := @Quiver.Hom C instC.toCategoryStruct.toQuiver x x
    let HC : Category.{wC} D := instC.homCategory x x
    let i : D := @CategoryStruct.id C instC.toCategoryStruct x
    let m : D := G.map (@CategoryStruct.id B instB.toCategoryStruct (F.obj a))
    let n : D := H.map (@CategoryStruct.id B instB.toCategoryStruct (F.obj a))
    let W : D := (m ≫ i) ≫ (i ≫ (n ≫ i))
    let s : D := @StrongTrans.app A instA C instC T T S a
    let e : @Iso D HC s W :=
      @eqToIso D HC s W (@BicatUnit.source_app A instA B instB C instC F G a)
    @Iso.trans D HC W s i (@Iso.symm D HC s W e)
        (@modIsoApp A instA C instC T T S idT
          (@BicatUnit.modIso A instA B instB C instC F G) a) =
      @BicatUnit.pointIso A instA B instB C instC F G a := by
  let T : A ⥤ᵖ C := F.comp G
  let S := @BicatUnit.source A instA B instB C instC F G
  let idT := @StrongTrans.id A instA C instC T
  let H : B ⥤ᵖ C := (@Pseudofunctor.id B instB).comp G
  let x : C := G.obj (F.obj a)
  let D := @Quiver.Hom C instC.toCategoryStruct.toQuiver x x
  let HC : Category.{wC} D := instC.homCategory x x
  let i : D := @CategoryStruct.id C instC.toCategoryStruct x
  let m : D := G.map (@CategoryStruct.id B instB.toCategoryStruct (F.obj a))
  let n : D := H.map (@CategoryStruct.id B instB.toCategoryStruct (F.obj a))
  let W : D := (m ≫ i) ≫ (i ≫ (n ≫ i))
  let s : D := @StrongTrans.app A instA C instC T T S a
  let e : @Iso D HC s W :=
    @eqToIso D HC s W (@BicatUnit.source_app A instA B instB C instC F G a)
  let X : @Iso D HC s i :=
    @modIsoApp A instA C instC T T S idT
      (@BicatUnit.modIso A instA B instB C instC F G) a
  let P : @Iso D HC W i := @BicatUnit.pointIso A instA B instB C instC F G a
  have h : X = @Iso.trans D HC s W i e P :=
    @BicatUnit.modIsoApp_eq_pointIso A instA B instB C instC F G a
  have hc := congrArg
    (fun Z : @Iso D HC s i =>
      @Iso.trans D HC W s i (@Iso.symm D HC s W e) Z) h
  change @Iso.trans D HC W s i (@Iso.symm D HC s W e) X = P
  exact hc.trans (@Iso.symm_self_id_assoc D HC s W i e P)

end CategoryTheory.Pseudofunctor.BicatNativeCoherenceTests.Unit

@[expose] public section

namespace CategoryTheory.Pseudofunctor.BicatNativeCoherenceTests.Pentagon

open Bicategory
open scoped CategoryTheory.Pseudofunctor.StrongTrans

universe wA wB wC wD wE vA vB vC vD vE uA uB uC uD uE

variable {A : Type uA} [instA : Bicategory.{wA, vA} A]
variable {B : Type uB} [instB : Bicategory.{wB, vB} B]
variable {C : Type uC} [instC : Bicategory.{wC, vC} C]
variable {D : Type uD} [instD : Bicategory.{wD, vD} D]
variable {E : Type uE} [instE : Bicategory.{wE, vE} E]

/-- Fifteen-level client: source and target are full strong transformations
between the actual left- and right-associated composite pseudofunctors. -/
def fullIso (F : A ⥤ᵖ B) (G : B ⥤ᵖ C) (H : C ⥤ᵖ D) (I : D ⥤ᵖ E) :
    @Iso
      (@StrongTrans A instA E instE (((F.comp G).comp H).comp I)
        (F.comp (G.comp (H.comp I))))
      (@StrongTrans.homCategory A instA E instE (((F.comp G).comp H).comp I)
        (F.comp (G.comp (H.comp I))))
      (@BicatPentagon.source A instA B instB C instC D instD E instE F G H I)
      (@BicatPentagon.target A instA B instB C instC D instD E instE F G H I) :=
  @BicatPentagon.modIso A instA B instB C instC D instD E instE F G H I

/-- Lock the pentagon source association and its two actual mapped identities. -/
theorem source_shape (F : A ⥤ᵖ B) (G : B ⥤ᵖ C) (H : C ⥤ᵖ D) (I : D ⥤ᵖ E)
    (a : A) :
    @StrongTrans.app A instA E instE (((F.comp G).comp H).comp I)
        (F.comp (G.comp (H.comp I)))
        (@BicatPentagon.source A instA B instB C instC D instD E instE F G H I) a =
      (I.map (𝟙 (H.obj (G.obj (F.obj a)))) ≫
        𝟙 (I.obj (H.obj (G.obj (F.obj a))))) ≫
      (𝟙 (I.obj (H.obj (G.obj (F.obj a)))) ≫
        (((G.comp H).comp I).map (𝟙 (F.obj a)) ≫
          𝟙 (I.obj (H.obj (G.obj (F.obj a)))))) :=
  @BicatPentagon.source_app A instA B instB C instC D instD E instE F G H I a

/-- Lock the weak two-associator target as i≫i, not a contracted identity. -/
theorem target_shape (F : A ⥤ᵖ B) (G : B ⥤ᵖ C) (H : C ⥤ᵖ D) (I : D ⥤ᵖ E)
    (a : A) :
    @StrongTrans.app A instA E instE (((F.comp G).comp H).comp I)
        (F.comp (G.comp (H.comp I)))
        (@BicatPentagon.target A instA B instB C instC D instD E instE F G H I) a =
      𝟙 (I.obj (H.obj (G.obj (F.obj a)))) ≫
        𝟙 (I.obj (H.obj (G.obj (F.obj a)))) :=
  @BicatPentagon.target_app A instA B instB C instC D instD E instE F G H I a

/-- Positive point-composition client: both actual boundary equalities and
the original left unitor are needed to reach the identity one-cell. -/
def point_to_identity (F : A ⥤ᵖ B) (G : B ⥤ᵖ C) (H : C ⥤ᵖ D) (I : D ⥤ᵖ E)
    (a : A) :
    let K : B ⥤ᵖ E := (G.comp H).comp I
    let x : E := I.obj (H.obj (G.obj (F.obj a)))
    let Q := @Quiver.Hom E instE.toCategoryStruct.toQuiver x x
    let HC : Category.{wE} Q := instE.homCategory x x
    let i : Q := @CategoryStruct.id E instE.toCategoryStruct x
    let m : Q := I.map
      (@CategoryStruct.id D instD.toCategoryStruct (H.obj (G.obj (F.obj a))))
    let n : Q := K.map (@CategoryStruct.id B instB.toCategoryStruct (F.obj a))
    @Iso Q HC ((m ≫ i) ≫ (i ≫ (n ≫ i))) i := by
  let T0 : A ⥤ᵖ E := ((F.comp G).comp H).comp I
  let T3 : A ⥤ᵖ E := F.comp (G.comp (H.comp I))
  let S : @StrongTrans A instA E instE T0 T3 :=
    @BicatPentagon.source A instA B instB C instC D instD E instE F G H I
  let T : @StrongTrans A instA E instE T0 T3 :=
    @BicatPentagon.target A instA B instB C instC D instD E instE F G H I
  let K : B ⥤ᵖ E := (G.comp H).comp I
  let x : E := I.obj (H.obj (G.obj (F.obj a)))
  let Q := @Quiver.Hom E instE.toCategoryStruct.toQuiver x x
  let HC : Category.{wE} Q := instE.homCategory x x
  let i : Q := @CategoryStruct.id E instE.toCategoryStruct x
  let m : Q := I.map
    (@CategoryStruct.id D instD.toCategoryStruct (H.obj (G.obj (F.obj a))))
  let n : Q := K.map (@CategoryStruct.id B instB.toCategoryStruct (F.obj a))
  let W : Q := (m ≫ i) ≫ (i ≫ (n ≫ i))
  let s : Q := @StrongTrans.app A instA E instE T0 T3 S a
  let t : Q := @StrongTrans.app A instA E instE T0 T3 T a
  let M : @Iso Q HC s t :=
    @modIsoApp A instA E instE T0 T3 S T
      (@BicatPentagon.modIso A instA B instB C instC D instD E instE F G H I) a
  have hs : s = W :=
    @BicatPentagon.source_app A instA B instB C instC D instD E instE F G H I a
  have ht : t = i ≫ i :=
    @BicatPentagon.target_app A instA B instB C instC D instD E instE F G H I a
  let left : @Iso Q HC W s := @eqToIso Q HC W s hs.symm
  let right : @Iso Q HC t (i ≫ i) := @eqToIso Q HC t (i ≫ i) ht
  let u : @Iso Q HC (i ≫ i) i := @Bicategory.leftUnitor E instE x x i
  exact @Iso.trans Q HC W (i ≫ i) i
    (@Iso.trans Q HC W t (i ≫ i)
      (@Iso.trans Q HC W s t left M) right) u

end CategoryTheory.Pseudofunctor.BicatNativeCoherenceTests.Pentagon
