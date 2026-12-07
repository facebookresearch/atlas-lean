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

public import MathlibExt.CategoryTheory.Tricategory.GrayMonoidal.Terminal
public import MathlibExt.CategoryTheory.Bicategory.Pseudofunctor.ModIsoApp
public import MathlibExt.CategoryTheory.Bicategory.Pseudofunctor.Constant
public import MathlibExt.CategoryTheory.Bicategory.Pseudofunctor.Singleton.Evaluation
public import Mathlib.CategoryTheory.Bicategory.FunctorBicategory.Pseudo
public import MathlibExt.CategoryTheory.Bicategory.HomotopyFixedPoint.TerminalNormalizationCoherence

import Mathlib.Tactic.CategoryTheory.Bicategory.Basic

/-!
# Actual constant terminal components and original component normalization

Use the existing Gray.Terminal and the canonical constant pseudofunctor.
Source and target object/cell universes are independent.
The constant section retains every original ambient one-cell and two-cell.
The whole comparison with arbitrary psi retains its possibly nonidentity J,
its ORIGINAL mapId, and its ORIGINAL mapComp via the actual native unit law.
This is component infrastructure for both genuine Nat comparisons; it does
not define the genuine fixed points or assume their missing cone laws.
-/

@[expose] public section

namespace CategoryTheory.Bicategory.IdentityLoop.TerminalComponent

open CategoryTheory Category Bicategory Pseudofunctor
open scoped Pseudofunctor.StrongTrans

universe wT vT uT wB vB uB

noncomputable section

/-- The ORIGINAL native pseudofunctor type at six independent levels. -/
abbrev Functors
    (B : Type uB) [bB : Bicategory.{wB, vB} B]
    (sourceStr : Bicategory.{wT, vT} GrayMonoidal.Gray.Terminal.{uT} := inferInstance) :=
  @Pseudofunctor GrayMonoidal.Gray.Terminal.{uT} sourceStr B bB

/-- The same original terminal point, at the source's original object level. -/
def sourcePoint : GrayMonoidal.Gray.Terminal.{uT} := ⟨⟩

variable {B : Type uB} [Bicategory.{wB, vB} B]

/-- The canonical constant pseudofunctor at the six original independent levels. -/
abbrev constant (x : B) : Functors.{wT, vT, uT, wB, vB, uB} B :=
  @Pseudofunctor.constant GrayMonoidal.Gray.Terminal.{uT}
    (inferInstance : Bicategory.{wT, vT} GrayMonoidal.Gray.Terminal.{uT})
    B (inferInstance : Bicategory.{wB, vB} B) x

/-- An original ambient one-cell gives an actual full transformation of constant components. -/
def constantTransformation {x y : B} (f : x ⟶ y) :
    constant.{wT, vT, uT} x ⟶ constant.{wT, vT, uT} y := by
  let sourceBicat : Bicategory.{wT, vT} GrayMonoidal.Gray.Terminal.{uT} := inferInstance
  let P : @Pseudofunctor GrayMonoidal.Gray.Terminal.{uT} sourceBicat B inferInstance :=
    constant.{wT, vT, uT, wB, vB, uB} x
  let Q : @Pseudofunctor GrayMonoidal.Gray.Terminal.{uT} sourceBicat B inferInstance :=
    constant.{wT, vT, uT, wB, vB, uB} y
  change @StrongTrans GrayMonoidal.Gray.Terminal.{uT} sourceBicat B inferInstance P Q
  exact {
    app := fun _ => f
    naturality := fun _ => (λ_ f) ≪≫ (ρ_ f).symm
    naturality_naturality := by
      intro s t h k η
      change (𝟙 (𝟙 x) ▷ f) ≫ ((λ_ f).hom ≫ (ρ_ f).inv) =
        ((λ_ f).hom ≫ (ρ_ f).inv) ≫ f ◁ 𝟙 (𝟙 y)
      rw [Bicategory.id_whiskerRight (𝟙 x) f, Bicategory.whiskerLeft_id f (𝟙 y)]
      simp only [Category.id_comp, Category.comp_id]
    naturality_id := by
      intro t
      rw [Pseudofunctor.constant_mapId, Pseudofunctor.constant_mapId]
      change ((λ_ f).hom ≫ (ρ_ f).inv) ≫ f ◁ 𝟙 (𝟙 y) =
        (𝟙 (𝟙 x) ▷ f) ≫ (λ_ f).hom ≫ (ρ_ f).inv
      rw [Bicategory.id_whiskerRight (𝟙 x) f, Bicategory.whiskerLeft_id f (𝟙 y)]
      simp only [Category.id_comp, Category.comp_id]
    naturality_comp := by
      intro s t r h k
      change ((λ_ f).hom ≫ (ρ_ f).inv) ≫
          f ◁ ((constant.{wT, vT, uT} y).mapComp h k).hom =
        ((constant.{wT, vT, uT} x).mapComp h k).hom ▷ f ≫
          (α_ (𝟙 x) (𝟙 x) f).hom ≫
          (𝟙 x) ◁ ((λ_ f).hom ≫ (ρ_ f).inv) ≫
          (α_ (𝟙 x) f (𝟙 y)).inv ≫
          ((λ_ f).hom ≫ (ρ_ f).inv) ▷ (𝟙 y) ≫
          (α_ f (𝟙 y) (𝟙 y)).hom
      have hy : (constant.{wT, vT, uT, wB, vB, uB} y).mapComp h k =
          (ρ_ (𝟙 y)).symm := @Pseudofunctor.constant_mapComp GrayMonoidal.Gray.Terminal.{uT}
            sourceBicat B (inferInstance : Bicategory.{wB, vB} B) y s t r h k
      have hx : (constant.{wT, vT, uT, wB, vB, uB} x).mapComp h k =
          (ρ_ (𝟙 x)).symm := @Pseudofunctor.constant_mapComp GrayMonoidal.Gray.Terminal.{uT}
            sourceBicat B (inferInstance : Bicategory.{wB, vB} B) x s t r h k
      rw [hy, hx]
      dsimp only [Iso.symm]
      bicategory
  }

/-- Literal original ambient one-cell component readback. -/
@[simp] theorem constantTransformation_app {x y : B} (f : x ⟶ y)
    (t : GrayMonoidal.Gray.Terminal.{uT}) :
    (constantTransformation.{wT, vT, uT} f).app t = f := rfl

/-- The whole native naturality Iso uses the same original ambient unitors. -/
theorem constantTransformation_naturality {x y : B} (f : x ⟶ y)
    {s t : GrayMonoidal.Gray.Terminal.{uT}} (h : s ⟶ t) :
    (constantTransformation.{wT, vT, uT} f).naturality h = (λ_ f) ≪≫ (ρ_ f).symm := rfl

/-- Every original ambient two-cell gives its original full modification. -/
def constantModification {x y : B} {f g : x ⟶ y} (η : f ⟶ g) :
    constantTransformation.{wT, vT, uT} f ⟶ constantTransformation.{wT, vT, uT} g where
  as.app := fun _ => η
  as.naturality := by
    intro s t h
    simp only [Pseudofunctor.constant_map, constantTransformation_naturality,
      Iso.trans_hom, Iso.symm_hom]
    bicategory

/-- Literal original ambient two-cell readback. -/
@[simp] theorem constantModification_app {x y : B} {f g : x ⟶ y} (η : f ⟶ g)
    (t : GrayMonoidal.Gray.Terminal.{uT}) :
    (constantModification.{wT, vT, uT} η).as.app t = η := rfl

/-- The original identity comparison as an actual whole modification Iso. -/
def constantIdentityIso (x : B) :
    constantTransformation.{wT, vT, uT} (𝟙 x) ≅ 𝟙 (constant.{wT, vT, uT} x) :=
  StrongTrans.isoMk (fun _ => Iso.refl (𝟙 x)) (by
    intro s t h
    simp only [Pseudofunctor.constant_map, constantTransformation_naturality,
      StrongTrans.categoryStruct_id_naturality_hom, Iso.refl_hom,
      Iso.trans_hom, Iso.symm_hom]
    bicategory)

/-- The original compositor as an actual whole modification Iso. -/
def constantCompositionIso {x y z : B} (f : x ⟶ y) (g : y ⟶ z) :
    constantTransformation.{wT, vT, uT} (f ≫ g) ≅
      constantTransformation.{wT, vT, uT} f ≫ constantTransformation.{wT, vT, uT} g :=
  StrongTrans.isoMk (fun _ => Iso.refl (f ≫ g)) (by
    intro s t h
    simp only [Pseudofunctor.constant_map, constantTransformation_naturality,
      StrongTrans.categoryStruct_comp_naturality_hom, constantTransformation_app,
      Iso.refl_hom, Iso.trans_hom, Iso.symm_hom]
    bicategory)

/-- The identity comparison preserves its original forward component literally. -/
@[simp] theorem constantIdentityIso_hom_app (x : B) (t : GrayMonoidal.Gray.Terminal.{uT}) :
    (constantIdentityIso.{wT, vT, uT} x).hom.as.app t = 𝟙 (𝟙 x) := rfl

/-- Its actual inverse component is retained independently. -/
@[simp] theorem constantIdentityIso_inv_app (x : B) (t : GrayMonoidal.Gray.Terminal.{uT}) :
    (constantIdentityIso.{wT, vT, uT} x).inv.as.app t = 𝟙 (𝟙 x) := rfl

/-- Whole compositor forward component at the original ambient composite. -/
@[simp] theorem constantCompositionIso_hom_app {x y z : B} (f : x ⟶ y) (g : y ⟶ z)
    (t : GrayMonoidal.Gray.Terminal.{uT}) :
    (constantCompositionIso.{wT, vT, uT} f g).hom.as.app t = 𝟙 (f ≫ g) := rfl

/-- Its actual inverse component is retained independently. -/
@[simp] theorem constantCompositionIso_inv_app {x y z : B} (f : x ⟶ y) (g : y ⟶ z)
    (t : GrayMonoidal.Gray.Terminal.{uT}) :
    (constantCompositionIso.{wT, vT, uT} f g).inv.as.app t = 𝟙 (f ≫ g) := rfl

/-- The actual full constant-section pseudofunctor, retaining every ambient cell. -/
def constantSection : B ⥤ᵖ Functors.{wT, vT, uT, wB, vB, uB} B where
  obj := constant
  map := constantTransformation
  map₂ := constantModification
  map₂_id := by intros; apply StrongTrans.homCategory.ext; intro t; rfl
  map₂_comp := by intros; apply StrongTrans.homCategory.ext; intro t; rfl
  mapId := constantIdentityIso
  mapComp := constantCompositionIso
  map₂_whisker_left := by
    intro x y z f g g' η
    apply StrongTrans.homCategory.ext
    intro t
    simp only [constantModification_app, constantTransformation_app,
      StrongTrans.homCategory_comp_as_app, StrongTrans.whiskerLeft_as_app,
      constantCompositionIso_hom_app, constantCompositionIso_inv_app]
    exact eq_conj_eqToHom (f ◁ η)
  map₂_whisker_right := by
    intro x y z f f' η g
    apply StrongTrans.homCategory.ext
    intro t
    simp only [constantModification_app, constantTransformation_app,
      StrongTrans.homCategory_comp_as_app, StrongTrans.whiskerRight_as_app,
      constantCompositionIso_hom_app, constantCompositionIso_inv_app]
    exact eq_conj_eqToHom (η ▷ g)
  map₂_left_unitor := by
    intro x y f
    apply StrongTrans.homCategory.ext
    intro t
    have hNative : (λ_ f).hom =
        𝟙 (𝟙 x ≫ f) ≫ 𝟙 (𝟙 x) ▷ f ≫ (λ_ f).hom := by
      simp only [Bicategory.id_whiskerRight, Category.id_comp]
    simp only [constantModification_app, constantTransformation_app,
      StrongTrans.homCategory_comp_as_app, StrongTrans.whiskerRight_as_app,
      StrongTrans.leftUnitor_hom_as_app, constantIdentityIso_hom_app,
      constantCompositionIso_hom_app]
    exact hNative
  map₂_right_unitor := by
    intro x y f
    apply StrongTrans.homCategory.ext
    intro t
    have hNative : (ρ_ f).hom =
        𝟙 (f ≫ 𝟙 y) ≫ f ◁ 𝟙 (𝟙 y) ≫ (ρ_ f).hom := by
      simp only [Bicategory.whiskerLeft_id, Category.id_comp]
    simp only [constantModification_app, constantTransformation_app,
      StrongTrans.homCategory_comp_as_app, StrongTrans.whiskerLeft_as_app,
      StrongTrans.rightUnitor_hom_as_app, constantIdentityIso_hom_app,
      constantCompositionIso_hom_app]
    exact hNative
  map₂_associator := by
    intro x y z r f g h
    apply StrongTrans.homCategory.ext
    intro t
    have hNative : (α_ f g h).hom =
        𝟙 ((f ≫ g) ≫ h) ≫ 𝟙 (f ≫ g) ▷ h ≫ (α_ f g h).hom ≫
          f ◁ 𝟙 (g ≫ h) ≫ 𝟙 (f ≫ g ≫ h) := by
      simp only [Bicategory.id_whiskerRight, Bicategory.whiskerLeft_id,
        Category.id_comp, Category.comp_id]
    simp only [constantModification_app, constantTransformation_app,
      StrongTrans.homCategory_comp_as_app, StrongTrans.whiskerLeft_as_app,
      StrongTrans.whiskerRight_as_app, StrongTrans.associator_hom_as_app,
      constantCompositionIso_hom_app, constantCompositionIso_inv_app]
    exact hNative

/-- Literal object readback of the constant section. -/
@[simp] theorem constantSection_obj (x : B) :
    (constantSection.{wT, vT, uT} (B := B)).obj x = constant.{wT, vT, uT} x := rfl

/-- Literal original one-cell readback. -/
@[simp] theorem constantSection_map {x y : B} (f : x ⟶ y) :
    (constantSection.{wT, vT, uT} (B := B)).map f = constantTransformation.{wT, vT, uT} f := rfl

/-- Literal original two-cell readback. -/
@[simp] theorem constantSection_map₂ {x y : B} {f g : x ⟶ y} (η : f ⟶ g) :
    (constantSection.{wT, vT, uT} (B := B)).map₂ η = constantModification.{wT, vT, uT} η := rfl

/-- Whole original identity comparison readback. -/
theorem constantSection_mapId (x : B) :
    (constantSection.{wT, vT, uT} (B := B)).mapId x = constantIdentityIso.{wT, vT, uT} x := rfl

/-- Whole original compositor readback. -/
theorem constantSection_mapComp {x y z : B} (f : x ⟶ y) (g : y ⟶ z) :
    (constantSection.{wT, vT, uT} (B := B)).mapComp f g =
      constantCompositionIso.{wT, vT, uT} f g := rfl

/- The original source identities carry BOTH cell levels explicitly. -/
/-- The original one-cell identity, with its source bicategory levels explicit. -/
abbrev sourceIdentity :=
  (@CategoryStruct.id GrayMonoidal.Gray.Terminal.{uT}
    (inferInstance : Bicategory.{wT, vT} GrayMonoidal.Gray.Terminal.{uT}).toCategoryStruct
    sourcePoint.{uT})

/-- The original identity two-cell, typed in the same actual terminal hom category. -/
abbrev sourceIdentityCell :=
  (@CategoryStruct.id
    (@Quiver.Hom GrayMonoidal.Gray.Terminal.{uT}
      (inferInstance : Bicategory.{wT, vT} GrayMonoidal.Gray.Terminal.{uT}).toQuiver
      sourcePoint.{uT} sourcePoint.{uT})
    ((inferInstance : Bicategory.{wT, vT} GrayMonoidal.Gray.Terminal.{uT}).homCategory
      sourcePoint.{uT} sourcePoint.{uT}).toCategoryStruct
    sourceIdentity.{wT, vT, uT})

variable (ψ : Functors.{wT, vT, uT, wB, vB, uB} B)

/-- The ORIGINAL psi compositor is determined by its ORIGINAL mapId via its native unit law. -/
theorem originalMapComp :
    ψ.mapComp sourceIdentity.{wT, vT, uT} sourceIdentity.{wT, vT, uT} =
      (λ_ (ψ.map sourceIdentity.{wT, vT, uT})).symm ≪≫
        whiskerRightIso (ψ.mapId sourcePoint).symm (ψ.map sourceIdentity.{wT, vT, uT}) := by
  apply Iso.ext
  rw [ψ.mapComp_id_left_hom]
  let sourceBicat : Bicategory.{wT, vT} GrayMonoidal.Gray.Terminal.{uT} := inferInstance
  let targetBicat : Bicategory.{wB, vB} B := inferInstance
  let P : @Pseudofunctor GrayMonoidal.Gray.Terminal.{uT} sourceBicat B targetBicat := ψ
  let t : GrayMonoidal.Gray.Terminal.{uT} := sourcePoint.{uT}
  let i : @Quiver.Hom GrayMonoidal.Gray.Terminal.{uT} sourceBicat.toQuiver t t :=
    @CategoryStruct.id GrayMonoidal.Gray.Terminal.{uT} sourceBicat.toCategoryStruct t
  have hTerminal :
      (@Bicategory.leftUnitor GrayMonoidal.Gray.Terminal.{uT} sourceBicat t t i).hom =
        @CategoryStruct.id
          (@Quiver.Hom GrayMonoidal.Gray.Terminal.{uT} sourceBicat.toQuiver t t)
          (sourceBicat.homCategory t t).toCategoryStruct i := rfl
  have hId := @PrelaxFunctor.map₂_id
    GrayMonoidal.Gray.Terminal.{uT} sourceBicat B targetBicat P.toPrelaxFunctor t t i
  rw [hTerminal, hId]
  have hNative {x : B} (J : x ⟶ x) (K : J ≅ 𝟙 x) :
      𝟙 J ≫ (λ_ J).inv ≫ K.inv ▷ J = (λ_ J).inv ≫ K.inv ▷ J :=
    Category.id_comp ((λ_ J).inv ≫ K.inv ▷ J)
  simp only [Iso.trans_hom, Iso.symm_hom, whiskerRightIso_hom]
  exact hNative (ψ.map sourceIdentity.{wT, vT, uT}) (ψ.mapId sourcePoint)

/-- Forward comparison keeps the possibly nonidentity J and its actual original mapId. -/
def forwardNaturality :
    ψ.map sourceIdentity.{wT, vT, uT} ≫ 𝟙 (ψ.obj sourcePoint) ≅
      𝟙 (ψ.obj sourcePoint) ≫ 𝟙 (ψ.obj sourcePoint) :=
  (ρ_ (ψ.map sourceIdentity.{wT, vT, uT})) ≪≫ ψ.mapId sourcePoint ≪≫
    (λ_ (𝟙 (ψ.obj sourcePoint))).symm

/-- The inverse comparison keeps the SAME original mapId inverse. -/
def reverseNaturality :
    𝟙 (ψ.obj sourcePoint) ≫ 𝟙 (ψ.obj sourcePoint) ≅
      𝟙 (ψ.obj sourcePoint) ≫ ψ.map sourceIdentity.{wT, vT, uT} :=
  (ρ_ (𝟙 (ψ.obj sourcePoint))) ≪≫ (ψ.mapId sourcePoint).symm ≪≫
    (λ_ (ψ.map sourceIdentity.{wT, vT, uT})).symm

/-- The same original mapId yields the full canonical forward comparison. -/
theorem forwardNaturality_eq_comparison :
    forwardNaturality ψ = (Bicategory.unitNaturalityIso (𝟙 (ψ.obj sourcePoint))
      (ψ.mapId sourcePoint) (Iso.refl (𝟙 (ψ.obj sourcePoint)))).symm :=
  (Coherence.comparison_to_identity (ψ.mapId sourcePoint)).symm

/-- The independently retained mapId inverse yields the full reverse comparison. -/
theorem reverseNaturality_eq_comparison :
    reverseNaturality ψ = (Bicategory.unitNaturalityIso (𝟙 (ψ.obj sourcePoint))
      (Iso.refl (𝟙 (ψ.obj sourcePoint))) (ψ.mapId sourcePoint)).symm :=
  (Coherence.comparison_from_identity (ψ.mapId sourcePoint)).symm

/-- The original unit law identifies its given compositor with the multiplication inverse. -/
theorem originalMapComp_eq_multiplication :
    ψ.mapComp sourceIdentity.{wT, vT, uT} sourceIdentity.{wT, vT, uT} =
      (UnitNormalization.unitMultiplication (ψ.mapId sourcePoint)).symm := by
  rw [originalMapComp ψ, Coherence.multiplication_inverse]

/-- The canonical singleton-source producer at the six actual source/target universes. -/
def normalizationEquivalence : ψ ≌ constant.{wT, vT, uT} (ψ.obj sourcePoint) :=
  @Pseudofunctor.SingletonSource.normalizationEquivalence
    GrayMonoidal.Gray.Terminal.{uT}
    (inferInstance : Bicategory.{wT, vT} GrayMonoidal.Gray.Terminal.{uT})
    inferInstance (fun _ _ => inferInstance) (fun _ _ _ _ => inferInstance)
    sourcePoint.{uT} B (inferInstance : Bicategory.{wB, vB} B) ψ

/-- The whole forward normalization uses the canonical unit-bicategory producer. -/
def toConstant : ψ ⟶ constant.{wT, vT, uT} (ψ.obj sourcePoint) :=
  (normalizationEquivalence ψ).hom

/-- The supplied original object retains its identity component. -/
@[simp] theorem toConstant_app : (toConstant ψ).app sourcePoint = 𝟙 (ψ.obj sourcePoint) :=
  Pseudofunctor.SingletonSource.normalizationEquivalence_hom_app_point sourcePoint ψ

/-- The whole forward square retains the original mapId and both ambient unitors. -/
theorem toConstant_naturality :
    (toConstant ψ).naturality sourceIdentity.{wT, vT, uT} = forwardNaturality ψ :=
  Pseudofunctor.SingletonSource.normalizationStrongTrans_naturality_point sourcePoint ψ

/-- The chosen inverse is the same canonical inverse used for the source unit. -/
def fromConstant : constant.{wT, vT, uT} (ψ.obj sourcePoint) ⟶ ψ :=
  (normalizationEquivalence ψ).inv

/-- Its actual inverse component is retained. -/
@[simp] theorem fromConstant_app : (fromConstant ψ).app sourcePoint = 𝟙 (ψ.obj sourcePoint) :=
  Pseudofunctor.SingletonSource.normalizationEquivalence_inv_app_point sourcePoint ψ

/-- The inverse square retains the same original identity constraint. -/
theorem fromConstant_naturality :
    (fromConstant ψ).naturality sourceIdentity.{wT, vT, uT} = reverseNaturality ψ := by
  have hApp : (fromConstant ψ).app sourcePoint = 𝟙 (ψ.obj sourcePoint) := fromConstant_app ψ
  let P : Functors.{wT, vT, uT, wB, vB, uB} B :=
    constant.{wT, vT, uT, wB, vB, uB} (ψ.obj sourcePoint.{uT})
  let forcedSquare (h : P.obj sourcePoint ⟶ ψ.obj sourcePoint) :
      P.map sourceIdentity.{wT, vT, uT} ≫ h ≅
        h ≫ ψ.map sourceIdentity.{wT, vT, uT} :=
    whiskerRightIso (P.mapId sourcePoint) h ≪≫ λ_ h ≪≫ (ρ_ h).symm ≪≫
      whiskerLeftIso h (ψ.mapId sourcePoint).symm
  have hForced {f g : P.obj sourcePoint ⟶ ψ.obj sourcePoint} (hfg : f = g) :
      HEq (forcedSquare f) (forcedSquare g) := by
    cases hfg
    rfl
  have hNat := (heq_of_eq
    (Pseudofunctor.StrongTrans.naturality_id_iso (fromConstant ψ) sourcePoint)).trans
      (hForced hApp)
  have hSquare : (fromConstant ψ).naturality sourceIdentity.{wT, vT, uT} =
      (Bicategory.unitNaturalityIso (𝟙 (ψ.obj sourcePoint))
        (Iso.refl (𝟙 (ψ.obj sourcePoint))) (ψ.mapId sourcePoint)).symm := by
    apply eq_of_heq
    refine hNat.trans ?_
    apply heq_of_eq
    apply Iso.ext
    simp only [forcedSquare, P,
      Pseudofunctor.constant_mapId, Iso.trans_hom, Iso.symm_hom,
      Iso.refl_hom, Bicategory.unitNaturalityIso_inv]
    rfl
  exact hSquare.trans (Coherence.comparison_from_identity (ψ.mapId sourcePoint))

/-- The canonical full unit modification retains the original right unitor. -/
def normalizationUnit : 𝟙 ψ ≅ toConstant ψ ≫ fromConstant ψ :=
  (normalizationEquivalence ψ).unit

/-- The canonical full counit retains the independently chosen original cap. -/
def normalizationCounit : fromConstant ψ ≫ toConstant ψ ≅
    𝟙 (constant.{wT, vT, uT} (ψ.obj sourcePoint)) :=
  (normalizationEquivalence ψ).counit

/-- Original forward unit component. -/
@[simp] theorem normalizationUnit_hom_app :
    (normalizationUnit ψ).hom.as.app sourcePoint = (ρ_ (𝟙 (ψ.obj sourcePoint))).inv :=
  congrArg Iso.hom
    (Pseudofunctor.SingletonSource.normalizationEquivalence_unit_app_point sourcePoint ψ)

/-- Original inverse unit component. -/
@[simp] theorem normalizationUnit_inv_app :
    (normalizationUnit ψ).inv.as.app sourcePoint = (ρ_ (𝟙 (ψ.obj sourcePoint))).hom :=
  congrArg Iso.inv
    (Pseudofunctor.SingletonSource.normalizationEquivalence_unit_app_point sourcePoint ψ)

/-- Original forward counit component. -/
@[simp] theorem normalizationCounit_hom_app :
    (normalizationCounit ψ).hom.as.app sourcePoint = (ρ_ (𝟙 (ψ.obj sourcePoint))).hom :=
  congrArg Iso.hom
    (Pseudofunctor.SingletonSource.normalizationEquivalence_counit_app_point sourcePoint ψ)

/-- Original inverse counit component. -/
@[simp] theorem normalizationCounit_inv_app :
    (normalizationCounit ψ).inv.as.app sourcePoint = (ρ_ (𝟙 (ψ.obj sourcePoint))).inv :=
  congrArg Iso.inv
    (Pseudofunctor.SingletonSource.normalizationEquivalence_counit_app_point sourcePoint ψ)

/-- Whole original forward transformation. -/
theorem normalizationEquivalence_hom : (normalizationEquivalence ψ).hom = toConstant ψ := rfl

/-- Whole original inverse transformation. -/
theorem normalizationEquivalence_inv : (normalizationEquivalence ψ).inv = fromConstant ψ := rfl

/-- Whole original unit modification. -/
theorem normalizationEquivalence_unit :
    (normalizationEquivalence ψ).unit = normalizationUnit ψ := rfl

/-- Whole original counit modification. -/
theorem normalizationEquivalence_counit :
    (normalizationEquivalence ψ).counit = normalizationCounit ψ := rfl

/-- The first triangle is the canonical native triangle for these same caps. -/
theorem normalizationEquivalence_left_triangle :
    leftZigzag (normalizationUnit ψ).hom (normalizationCounit ψ).hom =
      (λ_ (toConstant ψ)).hom ≫ (ρ_ (toConstant ψ)).inv :=
  (normalizationEquivalence ψ).left_triangle_hom

/-- The second triangle retains the same original inverse and caps. -/
theorem normalizationEquivalence_right_triangle :
    rightZigzag (normalizationUnit ψ).hom (normalizationCounit ψ).hom =
      (ρ_ (fromConstant ψ)).hom ≫ (λ_ (fromConstant ψ)).inv :=
  (normalizationEquivalence ψ).right_triangle_hom

end

end CategoryTheory.Bicategory.IdentityLoop.TerminalComponent
