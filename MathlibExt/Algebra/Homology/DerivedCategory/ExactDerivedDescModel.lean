/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import MathlibExt.Algebra.Homology.DerivedCategory.RightDerivedFunctorPullback

/-!
# Right-derived pullback on actual homotopy models

The descended comparison followed by a map to a target model is the raw
coefficient map followed by that model map and the actual target unit.
The model reader uses only the native exact-functor factorization.
-/

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Functor

universe uC vC uD vD uE vE wC wD wE

namespace CategoryTheory.Functor

variable {C : Type uC} {D : Type uD} {E : Type uE}
  [Category.{vC} C] [Category.{vD} D] [Category.{vE} E]
  [Abelian C] [Abelian D] [Abelian E]
  [HasDerivedCategory.{wC} C] [HasDerivedCategory.{wD} D] [HasDerivedCategory.{wE} E]
  (F : C ⥤ E) [F.Additive] (G : C ⥤ D) [G.Additive]
  [Limits.PreservesFiniteLimits G] [Limits.PreservesFiniteColimits G]
  (H : D ⥤ E) [H.Additive] (RH : DerivedCategory D ⥤ DerivedCategory E)
  (ηH : H.mapHomotopyCategory (ComplexShape.up ℤ) ⋙ DerivedCategory.Qh ⟶
    DerivedCategory.Qh ⋙ RH)
  (RF : DerivedCategory C ⥤ DerivedCategory E)
  (ηF : F.mapHomotopyCategory (ComplexShape.up ℤ) ⋙ DerivedCategory.Qh ⟶
    DerivedCategory.Qh ⋙ RF)
  [RF.IsRightDerivedFunctor ηF (HomotopyCategory.quasiIso C (ComplexShape.up ℤ))]

/-- The actual source unit, descended comparison and native model reader
factor through the literal raw map, model map and target unit. -/
@[reassoc]
theorem exactDerivedDesc_model_fac (τ : F ⟶ G ⋙ H)
    (K : HomotopyCategory C (ComplexShape.up ℤ))
    (J : HomotopyCategory D (ComplexShape.up ℤ))
    (q : (G.mapHomotopyCategory (ComplexShape.up ℤ)).obj K ⟶ J) :
    ηF.app K ≫ (exactDerivedDesc F G H RH ηH RF ηF τ).app
        (DerivedCategory.Qh.obj K) ≫
        RH.map (G.mapDerivedCategoryFactorsh.hom.app K ≫ DerivedCategory.Qh.map q) =
      DerivedCategory.Qh.map
        ((τ.mapHomotopyCategory (ComplexShape.up ℤ) ≫
          (mapHomotopyCategoryCompIso (Iso.refl (G ⋙ H)) (ComplexShape.up ℤ)).inv).app K) ≫
        (H.mapHomotopyCategory (ComplexShape.up ℤ) ⋙ DerivedCategory.Qh).map q ≫
        ηH.app J := by
  have hreader : RH.map (G.mapDerivedCategoryFactorsh.inv.app K) ≫
      RH.map (G.mapDerivedCategoryFactorsh.hom.app K ≫ DerivedCategory.Qh.map q) =
        RH.map (DerivedCategory.Qh.map q) := by
    rw [← RH.map_comp, ← Category.assoc, G.mapDerivedCategoryFactorsh.inv_hom_id_app,
      Category.id_comp]
  rw [← Category.assoc, exactDerivedDesc_fac_app]
  simp only [Category.assoc]
  rw [hreader]
  exact congrArg (fun a ↦ DerivedCategory.Qh.map
      ((τ.mapHomotopyCategory (ComplexShape.up ℤ) ≫
        (mapHomotopyCategoryCompIso (Iso.refl (G ⋙ H)) (ComplexShape.up ℤ)).inv).app K) ≫ a)
    (ηH.naturality q).symm

end CategoryTheory.Functor
