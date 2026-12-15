/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
-- Author: @toskua
module

public import MathlibExt.CategoryTheory.Abelian.Projective.ResolutionComparison

/-!
# Functorial models from a supplied family of native projective resolutions

The original family supplies the objects and augmentations. Native lifts
give its maps in the native homotopy category, with identity/composition
proved by native lift homotopies. Native projective-resolution comparison
then identifies this functor with the native chosen family and with any
other original supplied family, retaining every augmentation.
-/

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits

universe u v

namespace CategoryTheory.ProjectiveResolution

variable {C : Type u} [Category.{v} C] [Abelian C]

/-- A supplied family proves native existence without replacing its original models. -/
theorem hasResolutions_of_supplied (P : ∀ X : C, ProjectiveResolution X) :
    HasProjectiveResolutions C where
  out X := ⟨⟨P X⟩⟩

/-- The native homotopy functor keeps the given projective resolutions as its objects. -/
def suppliedModels (P : ∀ X : C, ProjectiveResolution X) :
    C ⥤ HomotopyCategory C (ComplexShape.down ℕ) where
  obj X := (HomotopyCategory.quotient C _).obj (P X).complex
  map {X Y} f := (HomotopyCategory.quotient C _).map (liftHom f (P X) (P Y)).hom
  map_id X := by
    rw [liftHom_hom, ← (HomotopyCategory.quotient C _).map_id]
    exact HomotopyCategory.eq_of_homotopy _ _ (liftIdHomotopy X (P X))
  map_comp {X Y Z} f g := by
    rw [liftHom_hom, liftHom_hom, liftHom_hom,
      ← (HomotopyCategory.quotient C _).map_comp]
    exact HomotopyCategory.eq_of_homotopy _ _ (liftCompHomotopy f g (P X) (P Y) (P Z))

@[simp] theorem suppliedModels_obj (P : ∀ X : C, ProjectiveResolution X) (X : C) :
    (suppliedModels P).obj X = (HomotopyCategory.quotient C _).obj (P X).complex := rfl

theorem suppliedModels_map (P : ∀ X : C, ProjectiveResolution X) {X Y : C} (f : X ⟶ Y) :
    (suppliedModels P).map f = (HomotopyCategory.quotient C _).map (lift f (P X) (P Y)) :=
  congrArg (HomotopyCategory.quotient C _).map (liftHom_hom f (P X) (P Y))

/-- A native augmented lift gives the same model map as the native chosen lift. -/
theorem suppliedModels_map_of_hom (P : ∀ X : C, ProjectiveResolution X) {X Y : C}
    {f : X ⟶ Y} (φ : ProjectiveResolution.Hom (P X) (P Y) f) :
    (suppliedModels P).map f = (HomotopyCategory.quotient C _).map φ.hom := by
  rw [suppliedModels_map]
  exact HomotopyCategory.eq_of_homotopy _ _
    (liftHomotopy f _ φ.hom (liftHom f (P X) (P Y)).hom_comp_π φ.hom_comp_π)

/-- Every original augmentation is retained naturally in the native homotopy category. -/
def suppliedAugmentation (P : ∀ X : C, ProjectiveResolution X) :
    suppliedModels P ⟶ ChainComplex.single₀ C ⋙ HomotopyCategory.quotient C _ where
  app X := (HomotopyCategory.quotient C _).map (P X).π
  naturality {X Y} f := by
    change (HomotopyCategory.quotient C _).map (liftHom f (P X) (P Y)).hom ≫
      (HomotopyCategory.quotient C _).map (P Y).π =
        (HomotopyCategory.quotient C _).map (P X).π ≫
          (HomotopyCategory.quotient C _).map ((ChainComplex.single₀ C).map f)
    rw [← (HomotopyCategory.quotient C _).map_comp,
      ← (HomotopyCategory.quotient C _).map_comp]
    exact congrArg (HomotopyCategory.quotient C _).map (liftHom f (P X) (P Y)).hom_comp_π

/-- The original native comparison supplies the natural comparison with the native chosen family. -/
def suppliedToChosen [HasProjectiveResolutions C] (P : ∀ X : C, ProjectiveResolution X) :
    suppliedModels P ≅ projectiveResolutions C :=
  NatIso.ofComponents (fun X => (P X).iso.symm) (by
    intro X Y f
    symm
    apply ProjectiveResolution.iso_inv_naturality f (P X) (P Y)
      (liftHom f (P X) (P Y)).hom
    simpa only [ChainComplex.single₀_map_f_zero] using
      (liftHom f (P X) (P Y)).hom_f_zero_comp_π_f_zero)

/-- The given family itself supplies existence for its native chosen-family comparison. -/
def suppliedToComputedChosen (P : ∀ X : C, ProjectiveResolution X) :
    letI := hasResolutions_of_supplied P
    suppliedModels P ≅ projectiveResolutions C := by
  letI := hasResolutions_of_supplied P
  exact suppliedToChosen P

/-- Any two actual supplied families are naturally isomorphic through native comparison. -/
def suppliedComparison (P Q : ∀ X : C, ProjectiveResolution X) :
    suppliedModels P ≅ suppliedModels Q := by
  letI := hasResolutions_of_supplied P
  exact suppliedToChosen P ≪≫ (suppliedToChosen Q).symm

private theorem nativeIso_hom_augmentation [HasProjectiveResolutions C]
    {X : C} (P : ProjectiveResolution X) : P.iso.hom ≫
      (HomotopyCategory.quotient C _).map P.π =
        (HomotopyCategory.quotient C _).map (projectiveResolution X).π := by
  change (HomotopyCategory.quotient C _).map (homotopyEquiv _ P).hom ≫
    (HomotopyCategory.quotient C _).map P.π = _
  rw [← (HomotopyCategory.quotient C _).map_comp, homotopyEquiv_hom_π]

private theorem nativeIso_inv_augmentation [HasProjectiveResolutions C]
    {X : C} (P : ProjectiveResolution X) : P.iso.inv ≫
      (HomotopyCategory.quotient C _).map (projectiveResolution X).π =
        (HomotopyCategory.quotient C _).map P.π := by
  apply (cancel_epi P.iso.hom).1
  rw [← Category.assoc, Iso.hom_inv_id, Category.id_comp,
    nativeIso_hom_augmentation]

/-- The natural family comparison retains the actual original augmentations. -/
theorem suppliedComparison_augmentation (P Q : ∀ X : C, ProjectiveResolution X) :
    (suppliedComparison P Q).hom ≫ suppliedAugmentation Q = suppliedAugmentation P := by
  letI := hasResolutions_of_supplied P
  ext X
  change ((P X).iso.inv ≫ (Q X).iso.hom) ≫
    (HomotopyCategory.quotient C _).map (Q X).π =
      (HomotopyCategory.quotient C _).map (P X).π
  rw [Category.assoc, nativeIso_hom_augmentation, nativeIso_inv_augmentation]

end CategoryTheory.ProjectiveResolution
