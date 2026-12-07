/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.CategoryTheory.Bicategory.HomotopyFixedPoint.ConstantTerminal
public import MathlibExt.CategoryTheory.Bicategory.Pseudofunctor.EvaluationAt
public import MathlibExt.CategoryTheory.Bicategory.Biequivalence
public import Mathlib.CategoryTheory.Functor.FullyFaithful

/-!
# Original terminal evaluation and its actual constant-section hom equivalence

Hesse–Valentino arXiv:1701.03895v2, Theorem4.3, pp.10–11: the
terminal-component normalization used when unpacking a genuine cone.
Every ambient one-cell and two-cell is retained. An arbitrary terminal-source
pseudofunctor keeps its original possibly nonidentity identity image and its
original mapId/mapComp. This is a generic component equivalence; no genuine
Nat object, action law or fixed-point comparison is redefined here.
-/

@[expose] public section

namespace CategoryTheory.Bicategory.IdentityLoop.TerminalComponent

open CategoryTheory Category Bicategory Pseudofunctor
open scoped Pseudofunctor.StrongTrans

universe wT vT uT wB vB uB

noncomputable section

variable {B : Type uB} [Bicategory.{wB, vB} B]

/-- Original hom evaluation at the same independently universed terminal point. -/
def pointHomFunctor (ψ φ : Functors.{wT, vT, uT, wB, vB, uB} B) :
    (ψ ⟶ φ) ⥤ (ψ.obj sourcePoint.{uT} ⟶ φ.obj sourcePoint.{uT}) :=
  StrongTrans.appFunctor ψ φ sourcePoint.{uT}

/-- An arbitrary original two-cell determines its whole terminal-source modification. -/
def liftModification (ψ φ : Functors.{wT, vT, uT, wB, vB, uB} B)
    {η θ : ψ ⟶ φ} (Γ : η.app sourcePoint.{uT} ⟶ θ.app sourcePoint.{uT}) : η ⟶ θ :=
  Pseudofunctor.SingletonSource.modificationOfComponent sourcePoint.{uT} Γ

/-- The lifted modification evaluates to the original two-cell literally. -/
@[simp] theorem liftModification_app
    (ψ φ : Functors.{wT, vT, uT, wB, vB, uB} B)
    {η θ : ψ ⟶ φ} (Γ : η.app sourcePoint.{uT} ⟶ θ.app sourcePoint.{uT}) :
    (liftModification ψ φ Γ).as.app sourcePoint.{uT} = Γ := rfl

/-- Terminal evaluation is fully faithful on the original two-cells. -/
def pointHomFullyFaithful (ψ φ : Functors.{wT, vT, uT, wB, vB, uB} B) :
    (pointHomFunctor ψ φ).FullyFaithful :=
  Pseudofunctor.SingletonSource.evaluationFullyFaithful sourcePoint.{uT} ψ φ

/-- The original inverse hom functor uses both actual normalization transformations. -/
def originalHomInverse (ψ φ : Functors.{wT, vT, uT, wB, vB, uB} B) :
    (ψ.obj sourcePoint.{uT} ⟶ φ.obj sourcePoint.{uT}) ⥤ (ψ ⟶ φ) :=
  (constantSection.{wT, vT, uT, wB, vB, uB} (B := B)).toPrelaxFunctor.mapFunctor
      (ψ.obj sourcePoint.{uT}) (φ.obj sourcePoint.{uT}) ⋙
    Bicategory.postcomp (constant.{wT, vT, uT} (ψ.obj sourcePoint.{uT})) (fromConstant φ) ⋙
    Bicategory.precomp φ (toConstant ψ)

/-- The inverse uses the original ambient one-cell between the same two normalization maps. -/
theorem originalHomInverse_obj (ψ φ : Functors.{wT, vT, uT, wB, vB, uB} B)
    (f : ψ.obj sourcePoint.{uT} ⟶ φ.obj sourcePoint.{uT}) :
    (originalHomInverse ψ φ).obj f =
      toConstant ψ ≫ constantTransformation.{wT, vT, uT} f ≫ fromConstant φ := rfl

/-- It transports the same original ambient two-cell by the actual native whiskerings. -/
theorem originalHomInverse_map (ψ φ : Functors.{wT, vT, uT, wB, vB, uB} B)
    {f g : ψ.obj sourcePoint.{uT} ⟶ φ.obj sourcePoint.{uT}} (Γ : f ⟶ g) :
    (originalHomInverse ψ φ).map Γ =
      toConstant ψ ◁ (constantModification.{wT, vT, uT} Γ ▷ fromConstant φ) := rfl

/-- Complete ambient component of the original inverse hom functor. -/
theorem originalHomInverse_app (ψ φ : Functors.{wT, vT, uT, wB, vB, uB} B)
    (f : ψ.obj sourcePoint.{uT} ⟶ φ.obj sourcePoint.{uT}) :
    ((originalHomInverse ψ φ).obj f).app sourcePoint.{uT} =
      𝟙 (ψ.obj sourcePoint.{uT}) ≫ f ≫ 𝟙 (φ.obj sourcePoint.{uT}) := rfl

/-- The hom counit keeps the original left and right ambient unitors. -/
def originalHomCounit (ψ φ : Functors.{wT, vT, uT, wB, vB, uB} B) :
    originalHomInverse ψ φ ⋙ pointHomFunctor ψ φ ≅
      𝟭 (ψ.obj sourcePoint.{uT} ⟶ φ.obj sourcePoint.{uT}) :=
  NatIso.ofComponents
    (fun f => (λ_ (f ≫ 𝟙 (φ.obj sourcePoint.{uT}))) ≪≫ (ρ_ f))
    (by
      intro f g Γ
      change (𝟙 (ψ.obj sourcePoint.{uT})) ◁ (Γ ▷ 𝟙 (φ.obj sourcePoint.{uT})) ≫
          ((λ_ (g ≫ 𝟙 (φ.obj sourcePoint.{uT}))).hom ≫ (ρ_ g).hom) =
        ((λ_ (f ≫ 𝟙 (φ.obj sourcePoint.{uT}))).hom ≫ (ρ_ f).hom) ≫ Γ
      simp only [Category.assoc]
      rw [Bicategory.leftUnitor_naturality_assoc, Bicategory.rightUnitor_naturality])

/-- The whole original unit component with both preimage endpoints specified. -/
def originalHomUnitComponent (ψ φ : Functors.{wT, vT, uT, wB, vB, uB} B) (η : ψ ⟶ φ) :
    η ≅ (originalHomInverse ψ φ).obj ((pointHomFunctor ψ φ).obj η) :=
  (pointHomFullyFaithful ψ φ).preimageIso
    (X := η) (Y := (originalHomInverse ψ φ).obj ((pointHomFunctor ψ φ).obj η))
    ((originalHomCounit ψ φ).app ((pointHomFunctor ψ φ).obj η)).symm

/-- The actual forward unit evaluates to the same inverse original counit. -/
theorem originalHomUnitComponent_hom
    (ψ φ : Functors.{wT, vT, uT, wB, vB, uB} B) (η : ψ ⟶ φ) :
    (pointHomFunctor ψ φ).map (originalHomUnitComponent ψ φ η).hom =
      ((originalHomCounit ψ φ).app ((pointHomFunctor ψ φ).obj η)).inv :=
  (pointHomFullyFaithful ψ φ).map_preimage _

/-- The hom unit is the whole original modification lifted from the inverse ambient unitor. -/
def originalHomUnit (ψ φ : Functors.{wT, vT, uT, wB, vB, uB} B) :
    𝟭 (ψ ⟶ φ) ≅ pointHomFunctor ψ φ ⋙ originalHomInverse ψ φ :=
  NatIso.ofComponents (originalHomUnitComponent ψ φ) (by
    intro η θ Γ
    apply (pointHomFullyFaithful ψ φ).map_injective
    simp only [Functor.map_comp, Functor.comp_map, Functor.id_map]
    rw [originalHomUnitComponent_hom ψ φ θ, originalHomUnitComponent_hom ψ φ η]
    have h := (originalHomCounit ψ φ).inv.naturality ((pointHomFunctor ψ φ).map Γ)
    simpa only [Functor.comp_map, Functor.id_map, Functor.comp_obj, Functor.id_obj,
      Iso.app_inv] using h)

/-- Explicit original hom equivalence, with both functors, both isos and the triangle. -/
def pointHomEquivalence (ψ φ : Functors.{wT, vT, uT, wB, vB, uB} B) :
    CategoryTheory.Equivalence (ψ ⟶ φ)
      (ψ.obj sourcePoint.{uT} ⟶ φ.obj sourcePoint.{uT}) where
  functor := pointHomFunctor ψ φ
  inverse := originalHomInverse ψ φ
  unitIso := originalHomUnit ψ φ
  counitIso := originalHomCounit ψ φ
  functor_unitIso_comp η := by
    change (pointHomFunctor ψ φ).map
        (originalHomUnitComponent ψ φ η).hom ≫
      ((originalHomCounit ψ φ).app ((pointHomFunctor ψ φ).obj η)).hom =
        𝟙 ((pointHomFunctor ψ φ).obj η)
    rw [originalHomUnitComponent_hom]
    exact ((originalHomCounit ψ φ).app ((pointHomFunctor ψ φ).obj η)).inv_hom_id

/-- The chosen inverse functor is retained literally. -/
theorem pointHomEquivalence_inverse (ψ φ : Functors.{wT, vT, uT, wB, vB, uB} B) :
    (pointHomEquivalence ψ φ).inverse = originalHomInverse ψ φ := rfl

/-- Original terminal-point evaluation is a biequivalence, keeping every ambient cell. -/
theorem point_isBiequivalence :
    (Pseudofunctor.evaluationAt.{wT, vT, uT, wB, vB, uB}
      (C := B) sourcePoint.{uT}).toPseudofunctor.IsBiequivalence where
  biessSurj x := ⟨constant.{wT, vT, uT} x, ⟨Bicategory.Equivalence.id x⟩⟩
  localEquivalence ψ φ := by
    change (pointHomFunctor ψ φ).IsEquivalence
    exact inferInstanceAs ((pointHomEquivalence ψ φ).functor.IsEquivalence)

/-- The same original constant section is a biequivalence in the other direction. -/
theorem constantSection_isBiequivalence :
    (constantSection.{wT, vT, uT, wB, vB, uB} (B := B)).IsBiequivalence where
  biessSurj ψ := ⟨ψ.obj sourcePoint.{uT}, ⟨(normalizationEquivalence ψ).symm⟩⟩
  localEquivalence x y := by
    let C := (constantSection.{wT, vT, uT, wB, vB, uB} (B := B)).toPrelaxFunctor.mapFunctor x y
    let P := pointHomFunctor (constant.{wT, vT, uT} x) (constant.{wT, vT, uT} y)
    have hP : P.IsEquivalence :=
      inferInstanceAs ((pointHomEquivalence
        (constant.{wT, vT, uT} x) (constant.{wT, vT, uT} y)).functor.IsEquivalence)
    have hCP : (C ⋙ P).IsEquivalence := by
      have hId : C ⋙ P = 𝟭 (x ⟶ y) := rfl
      rw [hId]
      exact (CategoryTheory.Equivalence.refl (C := x ⟶ y)).isEquivalence_functor
    exact @Functor.isEquivalence_of_comp_right _ _ _ _ _ _ C P hP hCP

end

end CategoryTheory.Bicategory.IdentityLoop.TerminalComponent
