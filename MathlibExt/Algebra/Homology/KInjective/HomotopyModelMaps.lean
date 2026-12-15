/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Algebra.Homology.DerivedCategory.Plus
public import Mathlib.Algebra.Homology.DerivedCategory.KInjective

/-!
# Canonical maps between original K-injective homotopy models

Native localization is bijective on morphisms into a K-injective
complex. Its actual inverse constructs a model map from an original
map and a quasi-isomorphic source model. The original square holds
in the bounded homotopy category, where it determines the map
uniquely. Identity, composition and changes of models follow from
the same native localization reader, without a global fullness
assumption or a supplied map between the models.
-/

@[expose] public noncomputable section

set_option autoImplicit false

open CategoryTheory CategoryTheory.Limits

universe u v w

namespace HomotopyCategory.Plus

variable {C : Type u} [Category.{v} C] [Abelian C] [HasDerivedCategory.{w} C]

/-- Native localization gives the actual equivalence of morphisms into a K-injective object. -/
def kInjectiveHomEquiv (I J : HomotopyCategory.Plus C) [J.obj.as.IsKInjective] :
    (I ⟶ J) ≃ (DerivedCategory.Plus.Qh.obj I ⟶ DerivedCategory.Plus.Qh.obj J) :=
  Equiv.ofBijective DerivedCategory.Plus.Qh.map
    (DerivedCategory.Plus.Qh_map_bijective_of_isKInjective I J inferInstance)

/-- The inverse reader is the same native localization map. -/
@[simp]
theorem kInjectiveHomEquiv_apply (I J : HomotopyCategory.Plus C) [J.obj.as.IsKInjective]
    (g : I ⟶ J) : kInjectiveHomEquiv I J g = DerivedCategory.Plus.Qh.map g := rfl

/-- The original map determines the model map through the native inverse hom equivalence. -/
def canonicalModelMap (A B I J : HomotopyCategory.Plus C) [J.obj.as.IsKInjective]
    (α : A ⟶ I) (hα : HomotopyCategory.Plus.quasiIso C α)
    (β : B ⟶ J) (f : A ⟶ B) : I ⟶ J := by
  letI : IsIso (DerivedCategory.Plus.Qh.map α) :=
    Localization.inverts DerivedCategory.Plus.Qh (HomotopyCategory.Plus.quasiIso C) α hα
  exact (kInjectiveHomEquiv I J).symm
    (inv (DerivedCategory.Plus.Qh.map α) ≫
      DerivedCategory.Plus.Qh.map f ≫ DerivedCategory.Plus.Qh.map β)

/-- The original localization formula reads the actual canonical model map. -/
@[reassoc]
theorem canonicalModelMap_Qh (A B I J : HomotopyCategory.Plus C) [J.obj.as.IsKInjective]
    (α : A ⟶ I) (hα : HomotopyCategory.Plus.quasiIso C α)
    (β : B ⟶ J) (f : A ⟶ B) :
    letI : IsIso (DerivedCategory.Plus.Qh.map α) :=
      Localization.inverts DerivedCategory.Plus.Qh (HomotopyCategory.Plus.quasiIso C) α hα
    DerivedCategory.Plus.Qh.map (canonicalModelMap A B I J α hα β f) =
      inv (DerivedCategory.Plus.Qh.map α) ≫
        DerivedCategory.Plus.Qh.map f ≫ DerivedCategory.Plus.Qh.map β := by
  letI : IsIso (DerivedCategory.Plus.Qh.map α) :=
    Localization.inverts DerivedCategory.Plus.Qh (HomotopyCategory.Plus.quasiIso C) α hα
  exact (kInjectiveHomEquiv I J).apply_symm_apply _

/-- The actual original square is earned in the bounded homotopy category. -/
@[reassoc]
theorem canonicalModelMap_square (A B I J : HomotopyCategory.Plus C) [J.obj.as.IsKInjective]
    (α : A ⟶ I) (hα : HomotopyCategory.Plus.quasiIso C α)
    (β : B ⟶ J) (f : A ⟶ B) :
    α ≫ canonicalModelMap A B I J α hα β f = f ≫ β := by
  letI : IsIso (DerivedCategory.Plus.Qh.map α) :=
    Localization.inverts DerivedCategory.Plus.Qh (HomotopyCategory.Plus.quasiIso C) α hα
  apply (kInjectiveHomEquiv A J).injective
  simp only [kInjectiveHomEquiv_apply, Functor.map_comp, canonicalModelMap_Qh,
    IsIso.hom_inv_id_assoc]

/-- The same original square uniquely determines a map into the K-injective model. -/
theorem canonicalModelMap_unique (A B I J : HomotopyCategory.Plus C) [J.obj.as.IsKInjective]
    (α : A ⟶ I) (hα : HomotopyCategory.Plus.quasiIso C α)
    (β : B ⟶ J) (f : A ⟶ B) (g : I ⟶ J) (hg : α ≫ g = f ≫ β) :
    g = canonicalModelMap A B I J α hα β f := by
  letI : IsIso (DerivedCategory.Plus.Qh.map α) :=
    Localization.inverts DerivedCategory.Plus.Qh (HomotopyCategory.Plus.quasiIso C) α hα
  apply (kInjectiveHomEquiv I J).injective
  apply (cancel_epi (DerivedCategory.Plus.Qh.map α)).mp
  simpa only [kInjectiveHomEquiv_apply, ← Functor.map_comp, canonicalModelMap_square] using
    congrArg DerivedCategory.Plus.Qh.map hg

/-- Original identity maps induce the actual identity of a K-injective model. -/
@[simp]
theorem canonicalModelMap_id (A I : HomotopyCategory.Plus C) [I.obj.as.IsKInjective]
    (α : A ⟶ I) (hα : HomotopyCategory.Plus.quasiIso C α) :
    canonicalModelMap A A I I α hα α (𝟙 A) = 𝟙 I := by
  exact (canonicalModelMap_unique A A I I α hα α (𝟙 A) (𝟙 I) (by simp)).symm

/-- Actual original composition induces composition of the canonical model maps. -/
@[reassoc]
theorem canonicalModelMap_comp (A B E I J K : HomotopyCategory.Plus C)
    [J.obj.as.IsKInjective] [K.obj.as.IsKInjective]
    (α : A ⟶ I) (hα : HomotopyCategory.Plus.quasiIso C α)
    (β : B ⟶ J) (hβ : HomotopyCategory.Plus.quasiIso C β)
    (γ : E ⟶ K) (f : A ⟶ B) (g : B ⟶ E) :
    canonicalModelMap A E I K α hα γ (f ≫ g) =
      canonicalModelMap A B I J α hα β f ≫ canonicalModelMap B E J K β hβ γ g := by
  apply (canonicalModelMap_unique A E I K α hα γ (f ≫ g) _ ?_).symm
  calc
    α ≫ (canonicalModelMap A B I J α hα β f ≫ canonicalModelMap B E J K β hβ γ g) =
        (f ≫ β) ≫ canonicalModelMap B E J K β hβ γ g := by
      rw [← Category.assoc, canonicalModelMap_square]
    _ = (f ≫ g) ≫ γ := by rw [Category.assoc, canonicalModelMap_square, ← Category.assoc]

/-- Two original quasi-isomorphic K-injective models have an earned canonical Iso. -/
def canonicalModelIso (A I J : HomotopyCategory.Plus C)
    [I.obj.as.IsKInjective] [J.obj.as.IsKInjective]
    (α : A ⟶ I) (hα : HomotopyCategory.Plus.quasiIso C α)
    (β : A ⟶ J) (hβ : HomotopyCategory.Plus.quasiIso C β) : I ≅ J where
  hom := canonicalModelMap A A I J α hα β (𝟙 A)
  inv := canonicalModelMap A A J I β hβ α (𝟙 A)
  hom_inv_id := by rw [← canonicalModelMap_comp, Category.id_comp, canonicalModelMap_id]
  inv_hom_id := by rw [← canonicalModelMap_comp, Category.id_comp, canonicalModelMap_id]

/-- The canonical comparison retains the same original model coaugmentation. -/
@[reassoc]
theorem canonicalModelIso_square (A I J : HomotopyCategory.Plus C)
    [I.obj.as.IsKInjective] [J.obj.as.IsKInjective]
    (α : A ⟶ I) (hα : HomotopyCategory.Plus.quasiIso C α)
    (β : A ⟶ J) (hβ : HomotopyCategory.Plus.quasiIso C β) :
    α ≫ (canonicalModelIso A I J α hα β hβ).hom = β := by
  simpa only [Category.id_comp] using canonicalModelMap_square A A I J α hα β (𝟙 A)

/-- The same original model gives the actual identity comparison. -/
@[simp]
theorem canonicalModelIso_refl (A I : HomotopyCategory.Plus C) [I.obj.as.IsKInjective]
    (α : A ⟶ I) (hα : HomotopyCategory.Plus.quasiIso C α) :
    canonicalModelIso A I I α hα α hα = Iso.refl I := by
  apply Iso.ext
  exact canonicalModelMap_id A I α hα

/-- Three original models satisfy the actual comparison cocycle law. -/
@[reassoc]
theorem canonicalModelIso_trans (A I J K : HomotopyCategory.Plus C)
    [I.obj.as.IsKInjective] [J.obj.as.IsKInjective] [K.obj.as.IsKInjective]
    (α : A ⟶ I) (hα : HomotopyCategory.Plus.quasiIso C α)
    (β : A ⟶ J) (hβ : HomotopyCategory.Plus.quasiIso C β)
    (γ : A ⟶ K) (hγ : HomotopyCategory.Plus.quasiIso C γ) :
    canonicalModelIso A I J α hα β hβ ≪≫ canonicalModelIso A J K β hβ γ hγ =
      canonicalModelIso A I K α hα γ hγ := by
  apply Iso.ext
  simpa only [Category.id_comp] using
    (canonicalModelMap_comp A A A I J K α hα β hβ γ (𝟙 A) (𝟙 A)).symm

end HomotopyCategory.Plus
