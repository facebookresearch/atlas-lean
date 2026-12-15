/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
-- Author: @toskua
module

public import MathlibExt.CategoryTheory.Abelian.Projective.ResolutionCoefficientNatTrans
public import MathlibExt.CategoryTheory.Abelian.Projective.SuppliedResolutionCoefficientCoherence

/-!
# Actual coefficient naturality of original supplied projective models

The original coefficient component and the native augmented comparison
maps give two actual maps from the mapped original model to the supplied
target model. Their common original augmented base earns a native lift
homotopy. The resulting pointwise square is the whole native natural
transformation square for the original supplied families.
-/

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits

universe u v u' v'

namespace CategoryTheory.ProjectiveResolution

variable {C : Type u} [Category.{v} C] [Abelian C]
variable {D : Type u'} [Category.{v'} D] [Abelian D]
variable {F G : C ⥤ D} [F.Additive] [G.Additive]
variable [F.PreservesProjectiveObjects] [G.PreservesProjectiveObjects]
variable [F.PreservesHomology] [G.PreservesHomology]

/-- The two actual augmented coefficient maps earn the original pointwise model square. -/
theorem suppliedCoefficientComparison_natTrans_app
    (P : ∀ X : C, ProjectiveResolution X) (Q : ∀ Y : D, ProjectiveResolution Y)
    (τ : F ⟶ G) (X : C) :
    (suppliedCoefficientComparison F P Q).hom.app X ≫ (suppliedModels Q).map (τ.app X) =
      (τ.mapHomotopyCategory (.down ℕ)).app ((suppliedModels P).obj X) ≫
        (suppliedCoefficientComparison G P Q).hom.app X := by
  have hτ : (τ.mapHomotopyCategory (.down ℕ)).app
      ((HomotopyCategory.quotient C _).obj (P X).complex) =
    (HomotopyCategory.quotient D _).map
      ((τ.mapHomologicalComplex (.down ℕ)).app (P X).complex) := rfl
  rw [suppliedCoefficientComparison_hom_app, suppliedModels_map, hτ,
    suppliedCoefficientComparison_hom_app, ← (HomotopyCategory.quotient D _).map_comp,
    ← (HomotopyCategory.quotient D _).map_comp]
  let φ := Hom.cast (Hom.comp
    (liftHom (𝟙 (F.obj X)) (F.mapProjectiveResolution (P X)) (Q (F.obj X)))
    (liftHom (τ.app X) (Q (F.obj X)) (Q (G.obj X)))) (Category.id_comp (τ.app X))
  let ψ := Hom.cast (Hom.comp (NatTrans.mapProjectiveResolution (P X) τ)
    (liftHom (𝟙 (G.obj X)) (G.mapProjectiveResolution (P X)) (Q (G.obj X))))
    (Category.comp_id (τ.app X))
  have h := HomotopyCategory.eq_of_homotopy φ.hom ψ.hom
    (liftHomotopy (τ.app X) _ _ φ.hom_comp_π ψ.hom_comp_π)
  simpa only [φ, ψ, Hom.cast_hom, Hom.comp_hom, liftHom_hom,
    NatTrans.mapProjectiveResolution_hom] using h

/-- The pointwise augmented maps give the whole original supplied-family coefficient square. -/
theorem suppliedCoefficientComparison_natTrans
    (P : ∀ X : C, ProjectiveResolution X) (Q : ∀ Y : D, ProjectiveResolution Y)
    (τ : F ⟶ G) :
    (suppliedCoefficientComparison F P Q).hom ≫ Functor.whiskerRight τ (suppliedModels Q) =
      Functor.whiskerLeft (suppliedModels P) (τ.mapHomotopyCategory (.down ℕ)) ≫
        (suppliedCoefficientComparison G P Q).hom := by
  ext X
  simpa only [NatTrans.comp_app, Functor.whiskerRight, Functor.whiskerLeft] using
    suppliedCoefficientComparison_natTrans_app P Q τ X

end CategoryTheory.ProjectiveResolution
