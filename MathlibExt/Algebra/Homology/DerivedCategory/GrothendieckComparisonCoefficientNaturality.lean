/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import MathlibExt.Algebra.Homology.DerivedCategory.GrothendieckCoefficientModels

/-!
# Coefficient naturality of ordinary Grothendieck composition

For \(F:C\to D\) and an additive transformation \(\tau:G\to G'\), the
original comparison from \(R^n(GF)\) to the iterated target commutes with
the actual derived coefficient map. The proof joins the four computed
model/unit squares. Source-injective acyclicity makes this same comparison
invertible, giving coefficient naturality of its earned inverse as well.
-/

@[expose] public noncomputable section
set_option autoImplicit false

open CategoryTheory CategoryTheory.Functor CategoryTheory.Limits

namespace CategoryTheory.Functor

universe uC vC wC uD vD wD uA vA wA

variable {C : Type uC} [Category.{vC} C] [Abelian C]
  [HasDerivedCategory.{wC} C] [EnoughInjectives C]
  {D : Type uD} [Category.{vD} D] [Abelian D]
  [HasDerivedCategory.{wD} D] [EnoughInjectives D]
  {A : Type uA} [Category.{vA} A] [Abelian A] [HasDerivedCategory.{wA} A]
  (F : C ⥤ D) [F.Additive] {G G' : D ⥤ A} [G.Additive] [G'.Additive]

/-- **Ordinary-composition coefficient square.** The map
\(R^n(F\tau)\) commutes with the canonical comparison to the same
iterated derived target, through its actual \(R^+\tau\) component.

Source: derived here. -/
@[reassoc]
theorem nativeGrothendieckOrdinaryCompositionComparison_coefficient_naturality
    (τ : G ⟶ G') (X : C) (n : ℕ) :
    ((whiskerLeft F τ).rightDerived n).app X ≫
        nativeGrothendieckOrdinaryCompositionComparison F G' X n =
      nativeGrothendieckOrdinaryCompositionComparison F G X n ≫
        (DerivedCategory.Plus.homologyFunctor A (n : ℤ)).map
          (τ.rightDerivedFunctorPlus.app
            (F.rightDerivedFunctorPlus.obj ((DerivedCategory.Plus.singleFunctor C 0).obj X))) := by
  let H := DerivedCategory.Plus.homologyFunctor A (n : ℤ)
  let I := RightDerivedFunctorPlusSingle.resPlus.obj X
  let K := nativeGrothendieckFirstCoefficientModel F X
  let oG := nativeGrothendieckOrdinaryCompositionModelIso F G X n
  let oG' := nativeGrothendieckOrdinaryCompositionModelIso F G' X n
  let cG := H.map
    (DerivedCategory.Plus.Qh.map (nativeGrothendieckCoefficientModelCompIso F G X).hom)
  let cG' := H.map
    (DerivedCategory.Plus.Qh.map (nativeGrothendieckCoefficientModelCompIso F G' X).hom)
  let uG := nativeGrothendieckSecondUnitModelMap F G X (n : ℤ)
  let uG' := nativeGrothendieckSecondUnitModelMap F G' X (n : ℤ)
  let tG := nativeGrothendieckIteratedTargetModelIso F G X (n : ℤ)
  let tG' := nativeGrothendieckIteratedTargetModelIso F G' X (n : ℤ)
  let a₀ := ((whiskerLeft F τ).rightDerived n).app X
  let a₁ := H.map (DerivedCategory.Plus.Qh.map ((whiskerLeft F τ).mapHomotopyCategoryPlus.app I))
  let a₂ := H.map (DerivedCategory.Plus.Qh.map (τ.mapHomotopyCategoryPlus.app K))
  let a₃ := H.map (τ.rightDerivedFunctorPlus.app (DerivedCategory.Plus.Qh.obj K))
  let a₄ := H.map (τ.rightDerivedFunctorPlus.app
    (F.rightDerivedFunctorPlus.obj ((DerivedCategory.Plus.singleFunctor C 0).obj X)))
  have h₀ : a₀ ≫ oG'.hom = oG.hom ≫ a₁ :=
    nativeGrothendieckOrdinaryCompositionModelIso_coefficient_naturality F τ X n
  have h₁ : a₁ ≫ cG' = cG ≫ a₂ :=
    nativeGrothendieckCoefficientModelCompIso_coefficient_naturality F τ X (n : ℤ)
  have h₂ : a₂ ≫ uG' = uG ≫ a₃ :=
    (nativeGrothendieckSecondUnitModelMap_coefficient_naturality F G τ X (n : ℤ)).symm
  have h₃ : a₄ ≫ tG'.hom = tG.hom ≫ a₃ :=
    nativeGrothendieckIteratedTargetModelIso_coefficient_naturality F τ X (n : ℤ)
  have hi : a₃ ≫ tG'.inv = tG.inv ≫ a₄ := by
    apply (cancel_mono tG'.hom).mp
    simp only [Category.assoc, Iso.inv_hom_id, Category.comp_id]
    rw [h₃, Iso.inv_hom_id_assoc]
  change a₀ ≫ (oG'.hom ≫ cG' ≫ uG' ≫ tG'.inv) =
    (oG.hom ≫ cG ≫ uG ≫ tG.inv) ≫ a₄
  calc
    _ = (a₀ ≫ oG'.hom) ≫ cG' ≫ uG' ≫ tG'.inv := by simp only [Category.assoc]
    _ = (oG.hom ≫ a₁) ≫ cG' ≫ uG' ≫ tG'.inv := by rw [h₀]
    _ = oG.hom ≫ (a₁ ≫ cG') ≫ uG' ≫ tG'.inv := by simp only [Category.assoc]
    _ = oG.hom ≫ (cG ≫ a₂) ≫ uG' ≫ tG'.inv := by rw [h₁]
    _ = oG.hom ≫ cG ≫ (a₂ ≫ uG') ≫ tG'.inv := by simp only [Category.assoc]
    _ = oG.hom ≫ cG ≫ (uG ≫ a₃) ≫ tG'.inv := by rw [h₂]
    _ = oG.hom ≫ cG ≫ uG ≫ (a₃ ≫ tG'.inv) := by simp only [Category.assoc]
    _ = oG.hom ≫ cG ≫ uG ≫ (tG.inv ≫ a₄) := by rw [hi]
    _ = _ := by simp only [Category.assoc]

variable [PreservesFiniteLimits G] [PreservesFiniteLimits G']

/-- **Inverse coefficient square of the earned abutment Iso.** When
both coefficients satisfy source-injective acyclicity, the same computed
ordinary-composition Isos transport \(R^+\tau\) to \(R^n(F\tau)\).

Source: derived here. -/
@[reassoc]
theorem nativeGrothendieckOrdinaryCompositionIso_inv_coefficient_naturality
    (hG : ∀ (J : C) [Injective J] (p : ℕ),
      IsZero ((G.rightDerived (p + 1)).obj (F.obj J)))
    (hG' : ∀ (J : C) [Injective J] (p : ℕ),
      IsZero ((G'.rightDerived (p + 1)).obj (F.obj J)))
    (τ : G ⟶ G') (X : C) (n : ℕ) :
    (nativeGrothendieckOrdinaryCompositionIso F G hG X n).inv ≫
        ((whiskerLeft F τ).rightDerived n).app X =
      (DerivedCategory.Plus.homologyFunctor A (n : ℤ)).map
          (τ.rightDerivedFunctorPlus.app
            (F.rightDerivedFunctorPlus.obj ((DerivedCategory.Plus.singleFunctor C 0).obj X))) ≫
        (nativeGrothendieckOrdinaryCompositionIso F G' hG' X n).inv := by
  apply (cancel_mono (nativeGrothendieckOrdinaryCompositionIso F G' hG' X n).hom).mp
  have h := nativeGrothendieckOrdinaryCompositionComparison_coefficient_naturality F τ X n
  change (nativeGrothendieckOrdinaryCompositionIso F G hG X n).inv ≫
      ((whiskerLeft F τ).rightDerived n).app X ≫
        nativeGrothendieckOrdinaryCompositionComparison F G' X n = _
  rw [h]
  change (nativeGrothendieckOrdinaryCompositionIso F G hG X n).inv ≫
      (nativeGrothendieckOrdinaryCompositionIso F G hG X n).hom ≫ _ = _
  simp only [Iso.inv_hom_id_assoc, Category.assoc, Iso.inv_hom_id, Category.comp_id]

end CategoryTheory.Functor
