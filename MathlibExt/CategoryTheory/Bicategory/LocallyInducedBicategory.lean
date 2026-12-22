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

public import Mathlib.CategoryTheory.Bicategory.LocallyDiscrete
public import Mathlib.CategoryTheory.Bicategory.Functor.Pseudofunctor
public import Mathlib.CategoryTheory.Functor.Currying
public import Mathlib.CategoryTheory.Equivalence
public import Mathlib.CategoryTheory.Whiskering
public import Mathlib.CategoryTheory.Products.Associator
public import MathlibExt.CategoryTheory.Bicategory.HorizontalComposition

/-!
# Locally induced bicategories from actual pseudofunctors

A native pseudofunctor from a locally discrete category determines a
strict bicategory with the original category's objects and one-cells.
Its two-cells are all the actual target two-cells between the given
images. Horizontal composition uses the native pseudofunctor's chosen
compositors. Its chosen associators and unitors are the original category
equalities, interpreted in these actual hom categories.

All coherence laws are derived from the given native pseudofunctor and
the source category laws. No equation about a proposed output bicategory
is an input, and no target two-cell uniqueness is required. All
source and target universe levels remain independent.
-/

@[expose] public section

namespace CategoryTheory.Bicategory

open Quiver
open scoped CategoryTheory.Prod

universe uC vC uB vB wB

variable {C : Type uC} [Category.{vC} C] {B : Type uB} [Bicategory.{wB, vB} B]

/-- The original object carrier, with its own locally induced dictionaries. -/
def LocallyInducedBicategory (_P : LocallyDiscrete C ⥤ᵖ B) := C

namespace LocallyInducedBicategory

variable (P : LocallyDiscrete C ⥤ᵖ B)

/-- The original category one-cell, before assigning its actual target two-cells. -/
def Hom (a b : LocallyInducedBicategory P) : Type vC :=
  (show C from a) ⟶ (show C from b)

/-- Outer composition and identities remain the original actual category operations. -/
instance categoryStruct : CategoryStruct (LocallyInducedBicategory P) where
  Hom := Hom P
  id a := 𝟙 (show C from a)
  comp {a b c} f g := (show (show C from a) ⟶ (show C from b) from f) ≫
    (show (show C from b) ⟶ (show C from c) from g)

/-- The actual source object as its object in the locally discrete native source. -/
def discreteObj (a : LocallyInducedBicategory P) : LocallyDiscrete C :=
  LocallyDiscrete.mk (show C from a)

/-- The original one-cell as the actual one-cell of the native locally discrete source. -/
def discreteHom {a b : LocallyInducedBicategory P} (f : Hom P a b) :
    discreteObj P a ⟶ discreteObj P b := ⟨f⟩

/-- The actual target object, fixed by the native pseudofunctor. -/
def obj (a : LocallyInducedBicategory P) : B := P.obj (discreteObj P a)

/-- The actual target one-cell corresponding to the original source one-cell. -/
def value {a b : LocallyInducedBicategory P} (f : Hom P a b) : obj P a ⟶ obj P b :=
  P.map (discreteHom P f)

/-- Every target two-cell is kept literally in the induced hom category. -/
instance homCategory (a b : LocallyInducedBicategory P) : Category.{wB} (Hom P a b) where
  Hom f g := value P f ⟶ value P g
  id f := 𝟙 (value P f)
  comp η θ := η ≫ θ
  id_comp η := Category.id_comp η
  comp_id η := Category.comp_id η
  assoc η θ κ := Category.assoc η θ κ

/-- Evaluation is the original native value on objects and the literal actual two-cell on maps. -/
def evaluationFunctor (a b : LocallyInducedBicategory P) :
    Hom P a b ⥤ (obj P a ⟶ obj P b) where
  obj f := value P f
  map η := η

/-- The inverse hom map is the same actual target two-cell. -/
def evaluationFullyFaithful (a b : LocallyInducedBicategory P) :
    (evaluationFunctor P a b).FullyFaithful where
  preimage η := η
  map_preimage _ := rfl
  preimage_map _ := rfl

variable {a b c d e : LocallyInducedBicategory P}

/-- The original category left identity equation, at the exact new one-cell type. -/
theorem id_comp_eq (f : Hom P a b) : 𝟙 a ≫ f = f :=
  @Category.id_comp C _ (show C from a) (show C from b) f

/-- The original category right identity equation, with no equation on target one-cells assumed. -/
theorem comp_id_eq (f : Hom P a b) : f ≫ 𝟙 b = f :=
  @Category.comp_id C _ (show C from a) (show C from b) f

/-- The original category associativity equation for the actual source one-cells. -/
theorem assoc_eq (f : Hom P a b) (g : Hom P b c) (h : Hom P c d) :
    (f ≫ g) ≫ h = f ≫ (g ≫ h) :=
  @Category.assoc C _ (show C from a) (show C from b) (show C from c) (show C from d) f g h

/-- Source identities keep their actual native locally discrete identity values. -/
theorem discreteHom_id (a : LocallyInducedBicategory P) :
    discreteHom P (𝟙 a) = 𝟙 (discreteObj P a) := rfl

/-- The source composition map is literally the locally discrete native composition. -/
theorem discreteHom_comp (f : Hom P a b) (g : Hom P b c) :
    discreteHom P (f ≫ g) = discreteHom P f ≫ discreteHom P g := rfl

/-- The full actual native identity comparison is retained. -/
def identityCap (a : LocallyInducedBicategory P) : value P (𝟙 a) ≅ 𝟙 (obj P a) :=
  P.mapId (discreteObj P a)

/-- The full actual native compositor is retained for each original composable pair. -/
def compositionCap (f : Hom P a b) (g : Hom P b c) :
    value P (f ≫ g) ≅ value P f ≫ value P g :=
  P.mapComp (discreteHom P f) (discreteHom P g)

/-- Source one-cell equalities have the native mapped equality image, without target thinness. -/
theorem equality_image {f g : Hom P a b} (h : f = g) :
    (evaluationFunctor P a b).map (eqToHom (C := Hom P a b) h) =
      P.map₂ (eqToHom (congrArg (discreteHom P) h)) := by
  subst g
  simp only [eqToHom_refl, Functor.map_id, PrelaxFunctor.map₂_id]
  rfl

/-- The whole equality Iso has the same native image, including its inverse. -/
theorem equality_iso_image {f g : Hom P a b} (h : f = g) :
    (evaluationFunctor P a b).mapIso (eqToIso (C := Hom P a b) h) =
      P.map₂Iso (eqToIso (congrArg (discreteHom P) h)) := by
  apply Iso.ext
  exact equality_image P h

/-- The category associator is the actual locally discrete source associator. -/
theorem discrete_associator (f : Hom P a b) (g : Hom P b c) (h : Hom P c d) :
    eqToIso (congrArg (discreteHom P) (assoc_eq P f g h)) =
      α_ (discreteHom P f) (discreteHom P g) (discreteHom P h) := by
  rw [Bicategory.Strict.associator_eqToIso]
  rfl

/-- The source left unitor is the actual category equality component. -/
theorem discrete_leftUnitor (f : Hom P a b) :
    eqToIso (congrArg (discreteHom P) (id_comp_eq P f)) = λ_ (discreteHom P f) := by
  rw [Bicategory.Strict.leftUnitor_eqToIso]
  rfl

/-- The source right unitor is its actual category equality component. -/
theorem discrete_rightUnitor (f : Hom P a b) :
    eqToIso (congrArg (discreteHom P) (comp_id_eq P f)) = ρ_ (discreteHom P f) := by
  rw [Bicategory.Strict.rightUnitor_eqToIso]
  rfl

/-- The actual source associativity equality has precisely the native compositor paste. -/
theorem associator_image (f : Hom P a b) (g : Hom P b c) (h : Hom P c d) :
    (evaluationFunctor P a d).map (eqToHom (C := Hom P a d) (assoc_eq P f g h)) =
      (compositionCap P (f ≫ g) h).hom ≫
        (compositionCap P f g).hom ▷ value P h ≫
        (α_ (value P f) (value P g) (value P h)).hom ≫
        value P f ◁ (compositionCap P g h).inv ≫
        (compositionCap P f (g ≫ h)).inv := by
  have hEquality := equality_image P (assoc_eq P f g h)
  have hIso := congrArg Iso.hom (discrete_associator P f g h)
  have hMap := congrArg (fun δ => P.map₂ δ) hIso
  exact hEquality.trans (hMap.trans
    (P.map₂_associator (discreteHom P f) (discreteHom P g) (discreteHom P h)))

/-- The actual source left-unit equality uses the original native identity and compositor caps. -/
theorem leftUnitor_image (f : Hom P a b) :
    (evaluationFunctor P a b).map (eqToHom (C := Hom P a b) (id_comp_eq P f)) =
      (compositionCap P (𝟙 a) f).hom ≫
        (identityCap P a).hom ▷ value P f ≫ (λ_ (value P f)).hom := by
  have hEquality := equality_image P (id_comp_eq P f)
  have hIso := congrArg Iso.hom (discrete_leftUnitor P f)
  have hMap := congrArg (fun δ => P.map₂ δ) hIso
  exact hEquality.trans (hMap.trans (P.map₂_left_unitor (discreteHom P f)))

/-- The actual right-unit equality retains the opposite native identity cap whisker. -/
theorem rightUnitor_image (f : Hom P a b) :
    (evaluationFunctor P a b).map (eqToHom (C := Hom P a b) (comp_id_eq P f)) =
      (compositionCap P f (𝟙 b)).hom ≫
        value P f ◁ (identityCap P b).hom ≫ (ρ_ (value P f)).hom := by
  have hEquality := equality_image P (comp_id_eq P f)
  have hIso := congrArg Iso.hom (discrete_rightUnitor P f)
  have hMap := congrArg (fun δ => P.map₂ δ) hIso
  exact hEquality.trans (hMap.trans (P.map₂_right_unitor (discreteHom P f)))

/-- Horizontal image composition keeps both arbitrary actual target two-cells. -/
def compositionImageFunctor (a b c : LocallyInducedBicategory P) :
    Hom P a b × Hom P b c ⥤ (obj P a ⟶ obj P c) :=
  (evaluationFunctor P a b).prod (evaluationFunctor P b c) ⋙
    horizontalCompFunctor (obj P a) (obj P b) (obj P c)

/-- Transport the actual image functor by the chosen native compositors. -/
def compositionEvaluationFunctor (a b c : LocallyInducedBicategory P) :
    Hom P a b × Hom P b c ⥤ (obj P a ⟶ obj P c) :=
  (compositionImageFunctor P a b c).copyObj (fun X => value P (X.1 ≫ X.2))
    (fun X => (compositionCap P X.1 X.2).symm)

/-- Horizontal composition in the original one-cell carrier, with literal target two-cell maps. -/
def compositionFunctor (a b c : LocallyInducedBicategory P) :
    Hom P a b × Hom P b c ⥤ Hom P a c where
  obj X := X.1 ≫ X.2
  map η := (compositionEvaluationFunctor P a b c).map η
  map_id X := (compositionEvaluationFunctor P a b c).map_id X
  map_comp η θ := (compositionEvaluationFunctor P a b c).map_comp η θ

/-- The chosen horizontal two-cell map retains both original target two-cells and both native bookends. -/
theorem compositionFunctor_map {f f' : Hom P a b} {g g' : Hom P b c}
    (η : f ⟶ f') (θ : g ⟶ g') :
    (compositionFunctor P a b c).map (η ×ₘ θ) =
      (compositionCap P f g).hom ≫ (η ▷ value P g) ≫
        (value P f' ◁ θ) ≫ (compositionCap P f' g').inv := by
  change (compositionCap P f g).hom ≫
      ((η ▷ value P g) ≫ (value P f' ◁ θ)) ≫ (compositionCap P f' g').inv = _
  simp only [Category.assoc]

/-- The full evaluation natural Iso has the original compositor at every pair. -/
def compositionEvaluationIso (a b c : LocallyInducedBicategory P) :
    compositionFunctor P a b c ⋙ evaluationFunctor P a c ≅ compositionImageFunctor P a b c :=
  ((compositionImageFunctor P a b c).isoCopyObj (fun X => value P (X.1 ≫ X.2))
    (fun X => (compositionCap P X.1 X.2).symm)).symm

/-- Naturality is proved for every original actual target two-cell pair. -/
theorem compositionEvaluation_naturality {f f' : Hom P a b} {g g' : Hom P b c}
    (η : f ⟶ f') (θ : g ⟶ g') :
    ((evaluationFunctor P a c).map
      ((compositionFunctor P a b c).map (η ×ₘ θ)) :
      value P (f ≫ g) ⟶ value P (f' ≫ g')) ≫ (compositionCap P f' g').hom =
      (compositionCap P f g).hom ≫ ((η ▷ value P g) ≫ (value P f' ◁ θ)) :=
  (compositionEvaluationIso P a b c).hom.naturality (η ×ₘ θ)

/-- Evaluation of an original triple keeps all three actual target one-cells and two-cells. -/
def tripleEvaluationFunctor (a b c d : LocallyInducedBicategory P) :
    Hom P a b × Hom P b c × Hom P c d ⥤
      (obj P a ⟶ obj P b) × (obj P b ⟶ obj P c) × (obj P c ⟶ obj P d) :=
  (evaluationFunctor P a b).prod ((evaluationFunctor P b c).prod (evaluationFunctor P c d))

/-- Left-associated source composition on the original triple category. -/
def assocLeftFunctor (a b c d : LocallyInducedBicategory P) :
    Hom P a b × Hom P b c × Hom P c d ⥤ Hom P a d :=
  prod.inverseAssociator (Hom P a b) (Hom P b c) (Hom P c d) ⋙
    (compositionFunctor P a b c).prod (𝟭 (Hom P c d)) ⋙ compositionFunctor P a c d

/-- Right-associated source composition on that same category of actual triples. -/
def assocRightFunctor (a b c d : LocallyInducedBicategory P) :
    Hom P a b × Hom P b c × Hom P c d ⥤ Hom P a d :=
  (𝟭 (Hom P a b)).prod (compositionFunctor P b c d) ⋙ compositionFunctor P a b d

/-- The actual two-stage left compositor paste, as a natural Iso on all target two-cells. -/
def assocEvaluationLeftIso (a b c d : LocallyInducedBicategory P) :
    assocLeftFunctor P a b c d ⋙ evaluationFunctor P a d ≅
      tripleEvaluationFunctor P a b c d ⋙
        horizontalAssocLeftFunctor (obj P a) (obj P b) (obj P c) (obj P d) := by
  let U := prod.inverseAssociator (Hom P a b) (Hom P b c) (Hom P c d)
  let V := U ⋙ (compositionFunctor P a b c).prod (𝟭 (Hom P c d))
  exact Functor.isoWhiskerLeft V (compositionEvaluationIso P a c d) ≪≫
    Functor.isoWhiskerLeft U
      (Functor.isoWhiskerRight
        (NatIso.prod (compositionEvaluationIso P a b c) (Iso.refl (evaluationFunctor P c d)))
        (horizontalCompFunctor (obj P a) (obj P c) (obj P d)))

/-- The two-stage right compositor paste retains both original native comparison Isos. -/
def assocEvaluationRightIso (a b c d : LocallyInducedBicategory P) :
    assocRightFunctor P a b c d ⋙ evaluationFunctor P a d ≅
      tripleEvaluationFunctor P a b c d ⋙
        horizontalAssocRightFunctor (obj P a) (obj P b) (obj P c) (obj P d) := by
  let V := (𝟭 (Hom P a b)).prod (compositionFunctor P b c d)
  exact Functor.isoWhiskerLeft V (compositionEvaluationIso P a b d) ≪≫
    Functor.isoWhiskerRight
      (NatIso.prod (Iso.refl (evaluationFunctor P a b)) (compositionEvaluationIso P b c d))
      (horizontalCompFunctor (obj P a) (obj P b) (obj P d))

/-- The left paste's full component consists of exactly its two original native comparators. -/
theorem assocEvaluationLeftIso_app
    (X : Hom P a b × Hom P b c × Hom P c d) :
    (assocEvaluationLeftIso P a b c d).app X =
      compositionCap P (X.1 ≫ X.2.1) X.2.2 ≪≫
        whiskerRightIso (compositionCap P X.1 X.2.1) (value P X.2.2) := by
  apply Iso.ext
  change (compositionCap P (X.1 ≫ X.2.1) X.2.2).hom ≫
      ((compositionCap P X.1 X.2.1).hom ▷ value P X.2.2 ≫
        (value P X.1 ≫ value P X.2.1) ◁ 𝟙 (value P X.2.2)) = _
  simp only [Iso.trans_hom, whiskerRightIso_hom, whiskerLeft_id, Category.comp_id]

/-- The right paste's full component retains its actual opposite comparison whisker. -/
theorem assocEvaluationRightIso_app
    (X : Hom P a b × Hom P b c × Hom P c d) :
    (assocEvaluationRightIso P a b c d).app X =
      compositionCap P X.1 (X.2.1 ≫ X.2.2) ≪≫
        whiskerLeftIso (value P X.1) (compositionCap P X.2.1 X.2.2) := by
  apply Iso.ext
  change (compositionCap P X.1 (X.2.1 ≫ X.2.2)).hom ≫
      (𝟙 (value P X.1) ▷ value P (X.2.1 ≫ X.2.2) ≫
        value P X.1 ◁ (compositionCap P X.2.1 X.2.2).hom) = _
  simp only [Iso.trans_hom, whiskerLeftIso_hom, id_whiskerRight, Category.id_comp]

/-- The associator image is a real natural pasting in the target bicategory. -/
def associatorImageIso (a b c d : LocallyInducedBicategory P) :
    assocLeftFunctor P a b c d ⋙ evaluationFunctor P a d ≅
      assocRightFunctor P a b c d ⋙ evaluationFunctor P a d :=
  assocEvaluationLeftIso P a b c d ≪≫
    Functor.isoWhiskerLeft (tripleEvaluationFunctor P a b c d)
      (horizontalAssociatorNatIso (obj P a) (obj P b) (obj P c) (obj P d)) ≪≫
    (assocEvaluationRightIso P a b c d).symm

/-- Native pseudofunctor coherence identifies the whole image with the original category equality. -/
theorem associatorImageIso_hom_app
    (X : Hom P a b × Hom P b c × Hom P c d) :
    (associatorImageIso P a b c d).hom.app X =
      (evaluationFunctor P a d).map
        (eqToHom (C := Hom P a d) (assoc_eq P X.1 X.2.1 X.2.2)) := by
  rcases X with ⟨f, g, h⟩
  change ((assocEvaluationLeftIso P a b c d).app (f, (g, h))).hom ≫
    ((α_ (value P f) (value P g) (value P h)).hom ≫
      ((assocEvaluationRightIso P a b c d).app (f, (g, h))).inv) = _
  rw [assocEvaluationLeftIso_app, assocEvaluationRightIso_app]
  simp only [Iso.trans_hom, Iso.trans_inv, whiskerRightIso_hom, whiskerLeftIso_inv]
  exact
    (@Category.assoc (obj P a ⟶ obj P d)
      (Bicategory.homCategory (obj P a) (obj P d)) _ _ _ _
      (compositionCap P (f ≫ g) h).hom
      ((compositionCap P f g).hom ▷ value P h)
      ((α_ (value P f) (value P g) (value P h)).hom ≫
        value P f ◁ (compositionCap P g h).inv ≫
        (compositionCap P f (g ≫ h)).inv)).trans (associator_image P f g h).symm

/-- The source associator is the exact equality Iso, with naturality for every actual target two-cell. -/
def associatorNatIso (a b c d : LocallyInducedBicategory P) :
    assocLeftFunctor P a b c d ≅ assocRightFunctor P a b c d :=
  NatIso.ofComponents
    (fun X => eqToIso (C := Hom P a d) (assoc_eq P X.1 X.2.1 X.2.2))
    (by
      intro X Y η
      have h := (associatorImageIso P a b c d).hom.naturality η
      rw [associatorImageIso_hom_app, associatorImageIso_hom_app] at h
      exact h)

/-- Original left identity insertion is actual source composition with the original category identity. -/
def leftUnitFunctor (a b : LocallyInducedBicategory P) : Hom P a b ⥤ Hom P a b :=
  CategoryTheory.Prod.sectR (C := Hom P a a) (𝟙 a : Hom P a a) (Hom P a b) ⋙
    compositionFunctor P a a b

/-- Original right identity insertion retains its opposite actual source slot. -/
def rightUnitFunctor (a b : LocallyInducedBicategory P) : Hom P a b ⥤ Hom P a b :=
  CategoryTheory.Prod.sectL (Hom P a b) (D := Hom P b b) (𝟙 b : Hom P b b) ⋙
    compositionFunctor P a b b

/-- The fixed-first horizontal image differs from ordinary left whiskering only by its actual identity. -/
def leftUnitImageReferenceIso (a b : LocallyInducedBicategory P) :
    CategoryTheory.Prod.sectR (C := Hom P a a) (𝟙 a : Hom P a a) (Hom P a b) ⋙
      compositionImageFunctor P a a b ≅
        evaluationFunctor P a b ⋙ Bicategory.precomp (obj P b) (value P (𝟙 a)) :=
  NatIso.ofComponents (fun f => Iso.refl (value P (𝟙 a) ≫ value P f)) (by
    intro f g η
    change ((𝟙 (value P (𝟙 a)) ▷ value P f) ≫ (value P (𝟙 a) ◁ η)) ≫ 𝟙 _ =
      𝟙 _ ≫ (value P (𝟙 a) ◁ η)
    simp only [id_whiskerRight, Category.id_comp, Category.comp_id])

/-- The fixed-second image retains the corresponding ordinary right whisker on every target two-cell. -/
def rightUnitImageReferenceIso (a b : LocallyInducedBicategory P) :
    CategoryTheory.Prod.sectL (Hom P a b) (D := Hom P b b) (𝟙 b : Hom P b b) ⋙
      compositionImageFunctor P a b b ≅
        evaluationFunctor P a b ⋙ Bicategory.postcomp (obj P a) (value P (𝟙 b)) :=
  NatIso.ofComponents (fun f => Iso.refl (value P f ≫ value P (𝟙 b))) (by
    intro f g η
    change ((η ▷ value P (𝟙 b)) ≫ (value P g ◁ 𝟙 (value P (𝟙 b)))) ≫ 𝟙 _ =
      𝟙 _ ≫ (η ▷ value P (𝟙 b))
    simp only [whiskerLeft_id, Category.comp_id, Category.id_comp])

/-- The complete left-unit image paste retains the actual native mapId, mapComp and target unitor. -/
def leftUnitImageIso (a b : LocallyInducedBicategory P) :
    leftUnitFunctor P a b ⋙ evaluationFunctor P a b ≅ evaluationFunctor P a b := by
  let L := CategoryTheory.Prod.sectR (C := Hom P a a) (𝟙 a : Hom P a a) (Hom P a b)
  exact Functor.isoWhiskerLeft L (compositionEvaluationIso P a a b) ≪≫
    leftUnitImageReferenceIso P a b ≪≫
      Functor.isoWhiskerLeft (evaluationFunctor P a b)
        ((Bicategory.precomposing (obj P a) (obj P a) (obj P b)).mapIso (identityCap P a)) ≪≫
      Functor.isoWhiskerLeft (evaluationFunctor P a b)
        (Bicategory.leftUnitorNatIso (obj P a) (obj P b))

/-- The complete right-unit image paste keeps the opposite actual identity whisker. -/
def rightUnitImageIso (a b : LocallyInducedBicategory P) :
    rightUnitFunctor P a b ⋙ evaluationFunctor P a b ≅ evaluationFunctor P a b := by
  let R := CategoryTheory.Prod.sectL (Hom P a b) (D := Hom P b b) (𝟙 b : Hom P b b)
  exact Functor.isoWhiskerLeft R (compositionEvaluationIso P a b b) ≪≫
    rightUnitImageReferenceIso P a b ≪≫
      Functor.isoWhiskerLeft (evaluationFunctor P a b)
        ((Bicategory.postcomposing (obj P a) (obj P b) (obj P b)).mapIso (identityCap P b)) ≪≫
      Functor.isoWhiskerLeft (evaluationFunctor P a b)
        (Bicategory.rightUnitorNatIso (obj P a) (obj P b))

/-- The left component retains precisely its original native identity cap and compositor. -/
theorem leftUnitImageIso_app (f : Hom P a b) :
    (leftUnitImageIso P a b).app f = compositionCap P (𝟙 a) f ≪≫
      whiskerRightIso (identityCap P a) (value P f) ≪≫ λ_ (value P f) := by
  apply Iso.ext
  change (compositionCap P (𝟙 a) f).hom ≫ 𝟙 _ ≫
      (identityCap P a).hom ▷ value P f ≫ (λ_ (value P f)).hom = _
  simp only [Iso.trans_hom, whiskerRightIso_hom, Category.id_comp]

/-- The right component retains the same actual identity cap at its original right endpoint. -/
theorem rightUnitImageIso_app (f : Hom P a b) :
    (rightUnitImageIso P a b).app f = compositionCap P f (𝟙 b) ≪≫
      whiskerLeftIso (value P f) (identityCap P b) ≪≫ ρ_ (value P f) := by
  apply Iso.ext
  change (compositionCap P f (𝟙 b)).hom ≫ 𝟙 _ ≫
      value P f ◁ (identityCap P b).hom ≫ (ρ_ (value P f)).hom = _
  simp only [Iso.trans_hom, whiskerLeftIso_hom, Category.id_comp]

/-- The full left-unit image is the actual mapped category equality, by the native pseudofunctor axiom. -/
theorem leftUnitImageIso_hom_app (f : Hom P a b) :
    (leftUnitImageIso P a b).hom.app f =
      (evaluationFunctor P a b).map (eqToHom (C := Hom P a b) (id_comp_eq P f)) :=
  (congrArg Iso.hom (leftUnitImageIso_app P f)).trans (leftUnitor_image P f).symm

/-- The same identification for the right-unit image retains its actual opposite cap. -/
theorem rightUnitImageIso_hom_app (f : Hom P a b) :
    (rightUnitImageIso P a b).hom.app f =
      (evaluationFunctor P a b).map (eqToHom (C := Hom P a b) (comp_id_eq P f)) :=
  (congrArg Iso.hom (rightUnitImageIso_app P f)).trans (rightUnitor_image P f).symm

/-- The chosen source left unitor is exactly its original category equality, natural for all actual two-cells. -/
def leftUnitorNatIso (a b : LocallyInducedBicategory P) : leftUnitFunctor P a b ≅ 𝟭 (Hom P a b) :=
  NatIso.ofComponents (fun f => eqToIso (C := Hom P a b) (id_comp_eq P f)) (by
    intro f g η
    have h := (leftUnitImageIso P a b).hom.naturality η
    rw [leftUnitImageIso_hom_app, leftUnitImageIso_hom_app] at h
    exact h)

/-- The right unitor uses its actual original right category equality with full target two-cell naturality. -/
def rightUnitorNatIso (a b : LocallyInducedBicategory P) : rightUnitFunctor P a b ≅ 𝟭 (Hom P a b) :=
  NatIso.ofComponents (fun f => eqToIso (C := Hom P a b) (comp_id_eq P f)) (by
    intro f g η
    have h := (rightUnitImageIso P a b).hom.naturality η
    rw [rightUnitImageIso_hom_app, rightUnitImageIso_hom_app] at h
    exact h)

/-- Actual left whiskering is the restriction of the constructed horizontal functor. -/
def whiskerLeftFunctor (a b c : LocallyInducedBicategory P) (f : Hom P a b) :
    Hom P b c ⥤ Hom P a c :=
  CategoryTheory.Prod.sectR (C := Hom P a b) f (Hom P b c) ⋙ compositionFunctor P a b c

/-- Actual right whiskering is its restriction in the opposite slot. -/
def whiskerRightFunctor (a b c : LocallyInducedBicategory P) (g : Hom P b c) :
    Hom P a b ⥤ Hom P a c :=
  CategoryTheory.Prod.sectL (Hom P a b) (D := Hom P b c) g ⋙ compositionFunctor P a b c

/-- The source associator retains the whole original category equality Iso. -/
theorem associatorNatIso_app (f : Hom P a b) (g : Hom P b c) (h : Hom P c d) :
    (associatorNatIso P a b c d).app (f, (g, h)) =
      eqToIso (C := Hom P a d) (assoc_eq P f g h) := by
  apply Iso.ext
  rfl

/-- The complete chosen left unitor is the original left category equality. -/
theorem leftUnitorNatIso_app (f : Hom P a b) :
    (leftUnitorNatIso P a b).app f = eqToIso (C := Hom P a b) (id_comp_eq P f) := by
  apply Iso.ext
  rfl

/-- The complete right unitor retains the original right category equality. -/
theorem rightUnitorNatIso_app (f : Hom P a b) :
    (rightUnitorNatIso P a b).app f = eqToIso (C := Hom P a b) (comp_id_eq P f) := by
  apply Iso.ext
  rfl

/-- Left whiskering keeps the actual target two-cell and both native compositor bookends. -/
theorem whiskerLeftFunctor_map (f : Hom P a b) {g h : Hom P b c} (η : g ⟶ h) :
    (whiskerLeftFunctor P a b c f).map η =
      (compositionCap P f g).hom ≫ (value P f ◁ η) ≫ (compositionCap P f h).inv := by
  change (compositionFunctor P a b c).map (𝟙 f ×ₘ η) = _
  rw [compositionFunctor_map]
  change (compositionCap P f g).hom ≫
      (𝟙 (value P f) ▷ value P g) ≫ (value P f ◁ η) ≫ (compositionCap P f h).inv = _
  simp only [id_whiskerRight, Category.id_comp]

/-- Right whiskering retains its actual native opposite compositor bookends. -/
theorem whiskerRightFunctor_map {f g : Hom P a b} (η : f ⟶ g) (h : Hom P b c) :
    (whiskerRightFunctor P a b c h).map η =
      (compositionCap P f h).hom ≫ (η ▷ value P h) ≫ (compositionCap P g h).inv := by
  change (compositionFunctor P a b c).map (η ×ₘ 𝟙 h) = _
  rw [compositionFunctor_map]
  change (compositionCap P f h).hom ≫
      (η ▷ value P h) ≫ (value P g ◁ 𝟙 (value P h)) ≫ (compositionCap P g h).inv = _
  simp only [whiskerLeft_id, Category.id_comp]

/-- Left whiskering of an equality cell is the actual equality of the original composite one-cells. -/
theorem whiskerLeftFunctor_map_eqToHom (f : Hom P a b) {g h : Hom P b c} (p : g = h) :
    (whiskerLeftFunctor P a b c f).map (eqToHom (C := Hom P b c) p) =
      eqToHom (C := Hom P a c) (congrArg (fun k : Hom P b c => f ≫ k) p) :=
  CategoryTheory.eqToHom_map (whiskerLeftFunctor P a b c f) p

/-- Right whiskering keeps the corresponding original one-cell equality, rather than an assumed two-cell law. -/
theorem whiskerRightFunctor_map_eqToHom {f g : Hom P a b} (p : f = g) (h : Hom P b c) :
    (whiskerRightFunctor P a b c h).map (eqToHom (C := Hom P a b) p) =
      eqToHom (C := Hom P a c) (congrArg (fun k : Hom P a b => k ≫ h) p) :=
  CategoryTheory.eqToHom_map (whiskerRightFunctor P a b c h) p

/-- The third-variable left composite uses the actual inner functor identity law. -/
theorem assocLeft_map_third (f : Hom P a b) (g : Hom P b c) {h h' : Hom P c d} (η : h ⟶ h') :
    (assocLeftFunctor P a b c d).map (𝟙 f ×ₘ (𝟙 g ×ₘ η)) =
      (whiskerLeftFunctor P a c d (f ≫ g)).map η := by
  change (compositionFunctor P a c d).map
      ((compositionFunctor P a b c).map (𝟙 (f, g)) ×ₘ η) = _
  rw [Functor.map_id]
  rfl

/-- Right-associated third-variable composition is the two actual left whiskers. -/
theorem assocRight_map_third (f : Hom P a b) (g : Hom P b c) {h h' : Hom P c d} (η : h ⟶ h') :
    (assocRightFunctor P a b c d).map (𝟙 f ×ₘ (𝟙 g ×ₘ η)) =
      (whiskerLeftFunctor P a b d f).map ((whiskerLeftFunctor P b c d g).map η) := rfl

/-- Left-associated first-variable composition retains the two actual right whiskers. -/
theorem assocLeft_map_first {f f' : Hom P a b} (η : f ⟶ f') (g : Hom P b c) (h : Hom P c d) :
    (assocLeftFunctor P a b c d).map (η ×ₘ (𝟙 g ×ₘ 𝟙 h)) =
      (whiskerRightFunctor P a c d h).map ((whiskerRightFunctor P a b c g).map η) := rfl

/-- Right-associated first-variable composition uses the actual inner composition-functor identity proof. -/
theorem assocRight_map_first {f f' : Hom P a b} (η : f ⟶ f') (g : Hom P b c) (h : Hom P c d) :
    (assocRightFunctor P a b c d).map (η ×ₘ (𝟙 g ×ₘ 𝟙 h)) =
      (whiskerRightFunctor P a b d (g ≫ h)).map η := by
  change (compositionFunctor P a b d).map
      (η ×ₘ (compositionFunctor P b c d).map (𝟙 (g, h))) = _
  rw [Functor.map_id]
  rfl

/-- The middle-variable left composite is the actual left whisker followed by the right whisker. -/
theorem assocLeft_map_middle (f : Hom P a b) {g g' : Hom P b c} (η : g ⟶ g') (h : Hom P c d) :
    (assocLeftFunctor P a b c d).map (𝟙 f ×ₘ (η ×ₘ 𝟙 h)) =
      (whiskerRightFunctor P a c d h).map ((whiskerLeftFunctor P a b c f).map η) := rfl

/-- The opposite middle-variable composite retains the two original actual whiskering operations. -/
theorem assocRight_map_middle (f : Hom P a b) {g g' : Hom P b c} (η : g ⟶ g') (h : Hom P c d) :
    (assocRightFunctor P a b c d).map (𝟙 f ×ₘ (η ×ₘ 𝟙 h)) =
      (whiskerLeftFunctor P a b d f).map ((whiskerRightFunctor P b c d h).map η) := rfl

/-- Actual left identity whiskering is conjugation by the original chosen equality unitor. -/
theorem id_whiskerLeft {f g : Hom P a b} (η : f ⟶ g) :
    (whiskerLeftFunctor P a a b (𝟙 a)).map η =
      ((leftUnitorNatIso P a b).app f).hom ≫ η ≫ ((leftUnitorNatIso P a b).app g).inv :=
  (NatIso.naturality_2 (leftUnitorNatIso P a b) η).symm

/-- The actual right identity whisker keeps the complete opposite chosen unitor. -/
theorem whiskerRight_id {f g : Hom P a b} (η : f ⟶ g) :
    (whiskerRightFunctor P a b b (𝟙 b)).map η =
      ((rightUnitorNatIso P a b).app f).hom ≫ η ≫ ((rightUnitorNatIso P a b).app g).inv :=
  (NatIso.naturality_2 (rightUnitorNatIso P a b) η).symm

/-- Composition of left whiskers follows from the full third-variable source associator naturality. -/
theorem comp_whiskerLeft (f : Hom P a b) (g : Hom P b c) {h h' : Hom P c d} (η : h ⟶ h') :
    (whiskerLeftFunctor P a c d (f ≫ g)).map η =
      ((associatorNatIso P a b c d).app (f, (g, h))).hom ≫
        (whiskerLeftFunctor P a b d f).map ((whiskerLeftFunctor P b c d g).map η) ≫
          ((associatorNatIso P a b c d).app (f, (g, h'))).inv := by
  have h := (NatIso.naturality_2 (associatorNatIso P a b c d) (𝟙 f ×ₘ (𝟙 g ×ₘ η))).symm
  rw [assocLeft_map_third, assocRight_map_third] at h
  exact h

/-- Composition of right whiskers follows from the full first-variable associator naturality. -/
theorem whiskerRight_comp {f f' : Hom P a b} (η : f ⟶ f') (g : Hom P b c) (h : Hom P c d) :
    (whiskerRightFunctor P a b d (g ≫ h)).map η =
      ((associatorNatIso P a b c d).app (f, (g, h))).inv ≫
        (whiskerRightFunctor P a c d h).map ((whiskerRightFunctor P a b c g).map η) ≫
          ((associatorNatIso P a b c d).app (f', (g, h))).hom := by
  have h := (NatIso.naturality_1 (associatorNatIso P a b c d) (η ×ₘ (𝟙 g ×ₘ 𝟙 h))).symm
  rw [assocLeft_map_first, assocRight_map_first] at h
  exact h

/-- Mixed whiskering follows from the actual middle-variable associator naturality. -/
theorem whisker_assoc (f : Hom P a b) {g g' : Hom P b c} (η : g ⟶ g') (h : Hom P c d) :
    (whiskerRightFunctor P a c d h).map ((whiskerLeftFunctor P a b c f).map η) =
      ((associatorNatIso P a b c d).app (f, (g, h))).hom ≫
        (whiskerLeftFunctor P a b d f).map ((whiskerRightFunctor P b c d h).map η) ≫
          ((associatorNatIso P a b c d).app (f, (g', h))).inv := by
  have h := (NatIso.naturality_2 (associatorNatIso P a b c d) (𝟙 f ×ₘ (η ×ₘ 𝟙 h))).symm
  rw [assocLeft_map_middle, assocRight_map_middle] at h
  exact h

/-- Exchange follows from the real horizontal functor on all actual two-cells, not a thinness assumption. -/
theorem whisker_exchange {f f' : Hom P a b} {g g' : Hom P b c} (η : f ⟶ f') (θ : g ⟶ g') :
    (whiskerLeftFunctor P a b c f).map θ ≫ (whiskerRightFunctor P a b c g').map η =
      (whiskerRightFunctor P a b c g).map η ≫ (whiskerLeftFunctor P a b c f').map θ := by
  change (compositionFunctor P a b c).map (𝟙 f ×ₘ θ) ≫
      (compositionFunctor P a b c).map (η ×ₘ 𝟙 g') =
    (compositionFunctor P a b c).map (η ×ₘ 𝟙 g) ≫
      (compositionFunctor P a b c).map (𝟙 f' ×ₘ θ)
  rw [← Functor.map_comp, ← Functor.map_comp]
  congr 1
  simp only [CategoryTheory.prod_comp, Category.id_comp, Category.comp_id]

/-- The pentagon compares only the actual original category associativity equations. -/
theorem pentagon (f : Hom P a b) (g : Hom P b c) (h : Hom P c d) (k : Hom P d e) :
    (whiskerRightFunctor P a d e k).map
        (((associatorNatIso P a b c d).app (f, (g, h))).hom) ≫
      ((associatorNatIso P a b d e).app (f, (g ≫ h, k))).hom ≫
      (whiskerLeftFunctor P a b e f).map
        (((associatorNatIso P b c d e).app (g, (h, k))).hom) =
      ((associatorNatIso P a c d e).app (f ≫ g, (h, k))).hom ≫
        ((associatorNatIso P a b c e).app (f, (g, h ≫ k))).hom := by
  simp only [associatorNatIso_app]
  change (whiskerRightFunctor P a d e k).map
      (eqToHom (C := Hom P a d) (assoc_eq P f g h)) ≫
      eqToHom (C := Hom P a e) (assoc_eq P f (g ≫ h) k) ≫
      (whiskerLeftFunctor P a b e f).map
        (eqToHom (C := Hom P b e) (assoc_eq P g h k)) =
    eqToHom (C := Hom P a e) (assoc_eq P (f ≫ g) h k) ≫
      eqToHom (C := Hom P a e) (assoc_eq P f g (h ≫ k))
  let eR : @Eq (Hom P a e) (((f ≫ g) ≫ h) ≫ k) ((f ≫ (g ≫ h)) ≫ k) :=
    congrArg (fun ξ : Hom P a d => (ξ ≫ k : Hom P a e)) (assoc_eq P f g h)
  let eB : @Eq (Hom P a e) ((f ≫ (g ≫ h)) ≫ k) (f ≫ ((g ≫ h) ≫ k)) :=
    assoc_eq P f (g ≫ h) k
  let eL : @Eq (Hom P a e) (f ≫ ((g ≫ h) ≫ k)) (f ≫ (g ≫ (h ≫ k))) :=
    congrArg (fun ξ : Hom P b e => (f ≫ ξ : Hom P a e)) (assoc_eq P g h k)
  let eD : @Eq (Hom P a e) (((f ≫ g) ≫ h) ≫ k) ((f ≫ g) ≫ (h ≫ k)) :=
    assoc_eq P (f ≫ g) h k
  let eE : @Eq (Hom P a e) ((f ≫ g) ≫ (h ≫ k)) (f ≫ (g ≫ (h ≫ k))) :=
    assoc_eq P f g (h ≫ k)
  have hR : (whiskerRightFunctor P a d e k).map
      (eqToHom (C := Hom P a d) (assoc_eq P f g h)) =
        eqToHom (C := Hom P a e) eR :=
    whiskerRightFunctor_map_eqToHom P (assoc_eq P f g h) k
  have hL : (whiskerLeftFunctor P a b e f).map
      (eqToHom (C := Hom P b e) (assoc_eq P g h k)) =
        eqToHom (C := Hom P a e) eL :=
    whiskerLeftFunctor_map_eqToHom P f (assoc_eq P g h k)
  have hPath : eqToHom (C := Hom P a e) eR ≫ eqToHom (C := Hom P a e) eB ≫
      eqToHom (C := Hom P a e) eL =
        eqToHom (C := Hom P a e) eD ≫ eqToHom (C := Hom P a e) eE := by
    calc
      _ = eqToHom (C := Hom P a e) (eR.trans (eB.trans eL)) :=
        (congrArg (fun δ => eqToHom (C := Hom P a e) eR ≫ δ)
          (eqToHom_trans (C := Hom P a e) eB eL)).trans
            (eqToHom_trans (C := Hom P a e) eR (eB.trans eL))
      _ = eqToHom (C := Hom P a e) (eD.trans eE) := by rfl
      _ = _ := (eqToHom_trans (C := Hom P a e) eD eE).symm
  exact (congrArg
    (fun δ => δ ≫ eqToHom (C := Hom P a e) eB ≫
      (whiskerLeftFunctor P a b e f).map
        (eqToHom (C := Hom P b e) (assoc_eq P g h k))) hR).trans
      ((congrArg (fun δ => eqToHom (C := Hom P a e) eR ≫
        eqToHom (C := Hom P a e) eB ≫ δ) hL).trans hPath)

/-- The triangle retains both original category unit equations and their actual equality-cell images. -/
theorem triangle (f : Hom P a b) (g : Hom P b c) :
    ((associatorNatIso P a b b c).app (f, ((𝟙 b : Hom P b b), g))).hom ≫
      (whiskerLeftFunctor P a b c f).map (((leftUnitorNatIso P b c).app g).hom) =
      (whiskerRightFunctor P a b c g).map (((rightUnitorNatIso P a b).app f).hom) := by
  simp only [associatorNatIso_app, leftUnitorNatIso_app, rightUnitorNatIso_app]
  change eqToHom (C := Hom P a c) (assoc_eq P f (𝟙 b) g) ≫
      (whiskerLeftFunctor P a b c f).map (eqToHom (C := Hom P b c) (id_comp_eq P g)) =
    (whiskerRightFunctor P a b c g).map (eqToHom (C := Hom P a b) (comp_id_eq P f))
  let eA : @Eq (Hom P a c) ((f ≫ 𝟙 b) ≫ g) (f ≫ (𝟙 b ≫ g)) :=
    assoc_eq P f (𝟙 b) g
  let eL : @Eq (Hom P a c) (f ≫ (𝟙 b ≫ g)) (f ≫ g) :=
    congrArg (fun ξ : Hom P b c => (f ≫ ξ : Hom P a c)) (id_comp_eq P g)
  let eR : @Eq (Hom P a c) ((f ≫ 𝟙 b) ≫ g) (f ≫ g) :=
    congrArg (fun ξ : Hom P a b => (ξ ≫ g : Hom P a c)) (comp_id_eq P f)
  have hL : (whiskerLeftFunctor P a b c f).map
      (eqToHom (C := Hom P b c) (id_comp_eq P g)) =
        eqToHom (C := Hom P a c) eL :=
    whiskerLeftFunctor_map_eqToHom P f (id_comp_eq P g)
  have hR : (whiskerRightFunctor P a b c g).map
      (eqToHom (C := Hom P a b) (comp_id_eq P f)) =
        eqToHom (C := Hom P a c) eR :=
    whiskerRightFunctor_map_eqToHom P (comp_id_eq P f) g
  have hPath : eqToHom (C := Hom P a c) eA ≫ eqToHom (C := Hom P a c) eL =
      eqToHom (C := Hom P a c) eR :=
    eqToHom_trans (C := Hom P a c) eA eL
  exact (congrArg (fun δ => eqToHom (C := Hom P a c) eA ≫ δ) hL).trans
    (hPath.trans hR.symm)

/-- The genuine full locally induced bicategory value, with its actual original one-cells and target two-cells. -/
@[instance_reducible]
def bicategory : Bicategory.{wB, vC} (LocallyInducedBicategory P) where
  toCategoryStruct := categoryStruct P
  homCategory := homCategory P
  whiskerLeft {a b c} f {_ _} η := (whiskerLeftFunctor P a b c f).map η
  whiskerRight {a b c} {_ _} η g := (whiskerRightFunctor P a b c g).map η
  associator {a b c d} f g h := (associatorNatIso P a b c d).app (f, (g, h))
  leftUnitor {a b} f := (leftUnitorNatIso P a b).app f
  rightUnitor {a b} f := (rightUnitorNatIso P a b).app f
  whiskerLeft_id {a b c} f g := (whiskerLeftFunctor P a b c f).map_id g
  whiskerLeft_comp {a b c} f {_ _ _} η θ := (whiskerLeftFunctor P a b c f).map_comp η θ
  id_whiskerLeft {_ _} {_ _} η := LocallyInducedBicategory.id_whiskerLeft P η
  comp_whiskerLeft {_ _ _ _} f g {_ _} η := LocallyInducedBicategory.comp_whiskerLeft P f g η
  id_whiskerRight {a b c} f g := (whiskerRightFunctor P a b c g).map_id f
  comp_whiskerRight {a b c} {_ _ _} η θ g := (whiskerRightFunctor P a b c g).map_comp η θ
  whiskerRight_id {_ _} {_ _} η := LocallyInducedBicategory.whiskerRight_id P η
  whiskerRight_comp {_ _ _ _} {_ _} η g h := LocallyInducedBicategory.whiskerRight_comp P η g h
  whisker_assoc {_ _ _ _} f {_ _} η h := LocallyInducedBicategory.whisker_assoc P f η h
  whisker_exchange {_ _ _} {_ _ _ _} η θ := LocallyInducedBicategory.whisker_exchange P η θ
  pentagon {_ _ _ _ _} f g h k := LocallyInducedBicategory.pentagon P f g h k
  triangle {_ _ _} f g := LocallyInducedBicategory.triangle P f g

attribute [local instance] bicategory

/-- Strictness uses the actual original category equalities and the exact chosen equality Isos. -/
theorem strict : @Bicategory.Strict (LocallyInducedBicategory P) (bicategory P) := by
  let := bicategory P
  exact {
    id_comp f := id_comp_eq P f
    comp_id f := comp_id_eq P f
    assoc f g h := assoc_eq P f g h
    leftUnitor_eqToIso f := leftUnitorNatIso_app P f
    rightUnitor_eqToIso f := rightUnitorNatIso_app P f
    associator_eqToIso f g h := associatorNatIso_app P f g h
  }

/-- Left evaluation preserves the whole actual left whisker conjugation formula. -/
theorem evaluation_whisker_left (f : Hom P a b) {g h : Hom P b c} (η : g ⟶ h) :
    (evaluationFunctor P a c).map ((whiskerLeftFunctor P a b c f).map η) =
      (compositionCap P f g).hom ≫ (value P f ◁ η) ≫ (compositionCap P f h).inv :=
  whiskerLeftFunctor_map P f η

/-- The actual opposite evaluation whisker keeps the same native compositor pair. -/
theorem evaluation_whisker_right {f g : Hom P a b} (η : f ⟶ g) (h : Hom P b c) :
    (evaluationFunctor P a c).map ((whiskerRightFunctor P a b c h).map η) =
      (compositionCap P f h).hom ≫ (η ▷ value P h) ≫ (compositionCap P g h).inv :=
  whiskerRightFunctor_map P η h

/-- The native evaluation pseudofunctor retains every actual target two-cell and both comparison caps. -/
def evaluationPseudofunctor :
    @Pseudofunctor (LocallyInducedBicategory P) (bicategory P) B inferInstance := by
  letI := bicategory P
  exact {
    toPrelaxFunctor := PrelaxFunctor.mkOfHomFunctors (obj P) (evaluationFunctor P)
    mapId a := identityCap P a
    mapComp f g := compositionCap P f g
    map₂_whisker_left {a b c} f {g h} η := evaluation_whisker_left P f η
    map₂_whisker_right {a b c} {f g} η h := evaluation_whisker_right P η h
    map₂_associator f g h := by
      change (evaluationFunctor P _ _).map
        (((associatorNatIso P _ _ _ _).app (f, (g, h))).hom) = _
      rw [associatorNatIso_app]
      exact associator_image P f g h
    map₂_left_unitor f := by
      change (evaluationFunctor P _ _).map (((leftUnitorNatIso P _ _).app f).hom) = _
      rw [leftUnitorNatIso_app]
      exact leftUnitor_image P f
    map₂_right_unitor f := by
      change (evaluationFunctor P _ _).map (((rightUnitorNatIso P _ _).app f).hom) = _
      rw [rightUnitorNatIso_app]
      exact rightUnitor_image P f
  }

/-- The evaluation map on original source one-cells is the actual given native value. -/
theorem evaluationPseudofunctor_map (f : Hom P a b) :
    (evaluationPseudofunctor P).map f = value P f := rfl

/-- Evaluation keeps the original actual target two-cell literally. -/
theorem evaluationPseudofunctor_map₂ {f g : Hom P a b} (η : f ⟶ g) :
    (evaluationPseudofunctor P).map₂ η = η := rfl

/-- The complete selected evaluation identity cap is the actual given native mapId. -/
theorem evaluationPseudofunctor_mapId (a : LocallyInducedBicategory P) :
    (evaluationPseudofunctor P).mapId a = identityCap P a := rfl

/-- The complete selected evaluation compositor is the original native mapComp, not a supplied output law. -/
theorem evaluationPseudofunctor_mapComp (f : Hom P a b) (g : Hom P b c) :
    (evaluationPseudofunctor P).mapComp f g = compositionCap P f g := rfl

end LocallyInducedBicategory

end CategoryTheory.Bicategory

#print axioms CategoryTheory.Bicategory.LocallyInducedBicategory.bicategory
#print axioms CategoryTheory.Bicategory.LocallyInducedBicategory.strict
#print axioms CategoryTheory.Bicategory.LocallyInducedBicategory.evaluationPseudofunctor
