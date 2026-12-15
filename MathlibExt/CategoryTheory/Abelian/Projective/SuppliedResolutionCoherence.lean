/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
-- Author: @toskua
module

public import MathlibExt.CategoryTheory.Abelian.Projective.SuppliedResolutionModels

/-!
# Coherence of comparisons between original supplied projective models

The natural comparison is the homotopy class of the native identity lift
between the original two models. Native lift homotopies prove this
characteristic independently of the intermediate chosen family. The
actual comparisons therefore satisfy identity, inverse and composition
laws while retaining every original augmentation.
-/

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits

universe u v

namespace CategoryTheory.ProjectiveResolution

variable {C : Type u} [Category.{v} C] [Abelian C]

/-- Native homotopy comparison eliminates the intermediate chosen resolution. -/
theorem suppliedComparison_hom_app (P Q : ∀ X : C, ProjectiveResolution X) (X : C) :
    (suppliedComparison P Q).hom.app X =
      (HomotopyCategory.quotient C _).map (lift (𝟙 X) (P X) (Q X)) := by
  letI := hasResolutions_of_supplied P
  let R := projectiveResolution X
  let φ := Hom.cast (Hom.comp (liftHom (𝟙 X) (P X) R) (liftHom (𝟙 X) R (Q X)))
    (Category.id_comp (𝟙 X))
  change (HomotopyCategory.quotient C _).map (lift (𝟙 X) (P X) R) ≫
      (HomotopyCategory.quotient C _).map (lift (𝟙 X) R (Q X)) = _
  rw [← (HomotopyCategory.quotient C _).map_comp]
  exact HomotopyCategory.eq_of_homotopy _ _
    (liftHomotopy (𝟙 X) _ _ φ.hom_comp_π (liftHom (𝟙 X) (P X) (Q X)).hom_comp_π)

/-- The inverse comparison has the actual native identity lift in the opposite direction. -/
theorem suppliedComparison_inv_app (P Q : ∀ X : C, ProjectiveResolution X) (X : C) :
    (suppliedComparison P Q).inv.app X =
      (HomotopyCategory.quotient C _).map (lift (𝟙 X) (Q X) (P X)) := by
  letI := hasResolutions_of_supplied P
  let R := projectiveResolution X
  let φ := Hom.cast (Hom.comp (liftHom (𝟙 X) (Q X) R) (liftHom (𝟙 X) R (P X)))
    (Category.id_comp (𝟙 X))
  change (HomotopyCategory.quotient C _).map (lift (𝟙 X) (Q X) R) ≫
      (HomotopyCategory.quotient C _).map (lift (𝟙 X) R (P X)) = _
  rw [← (HomotopyCategory.quotient C _).map_comp]
  exact HomotopyCategory.eq_of_homotopy _ _
    (liftHomotopy (𝟙 X) _ _ φ.hom_comp_π (liftHom (𝟙 X) (Q X) (P X)).hom_comp_π)

/-- Any actual augmented identity comparison gives the same canonical family component. -/
theorem suppliedComparison_hom_app_of_hom (P Q : ∀ X : C, ProjectiveResolution X) (X : C)
    (φ : ProjectiveResolution.Hom (P X) (Q X) (𝟙 X)) :
    (suppliedComparison P Q).hom.app X = (HomotopyCategory.quotient C _).map φ.hom := by
  rw [suppliedComparison_hom_app]
  exact HomotopyCategory.eq_of_homotopy _ _
    (liftHomotopy (𝟙 X) _ _ (liftHom (𝟙 X) (P X) (Q X)).hom_comp_π φ.hom_comp_π)

/-- Comparing an original supplied family to itself is the original identity transformation. -/
theorem suppliedComparison_self_hom (P : ∀ X : C, ProjectiveResolution X) :
    (suppliedComparison P P).hom = 𝟙 (suppliedModels P) := by
  ext X
  rw [suppliedComparison_hom_app]
  change (HomotopyCategory.quotient C _).map (lift (𝟙 X) (P X) (P X)) = 𝟙 _
  rw [← (HomotopyCategory.quotient C _).map_id]
  exact HomotopyCategory.eq_of_homotopy _ _ (liftIdHomotopy X (P X))

/-- The actual comparison maps compose independently of all intermediate model choices. -/
theorem suppliedComparison_comp_hom (P Q S : ∀ X : C, ProjectiveResolution X) :
    (suppliedComparison P Q).hom ≫ (suppliedComparison Q S).hom =
      (suppliedComparison P S).hom := by
  ext X
  rw [NatTrans.comp_app, suppliedComparison_hom_app, suppliedComparison_hom_app,
    suppliedComparison_hom_app, ← (HomotopyCategory.quotient C _).map_comp]
  have h := HomotopyCategory.eq_of_homotopy _ _
    (liftCompHomotopy (𝟙 X) (𝟙 X) (P X) (Q X) (S X))
  simpa only [Category.id_comp] using h.symm

/-- Reversing the actual supplied-family comparison gives its actual inverse. -/
theorem suppliedComparison_reverse_hom (P Q : ∀ X : C, ProjectiveResolution X) :
    (suppliedComparison Q P).hom = (suppliedComparison P Q).inv := by
  ext X
  rw [suppliedComparison_hom_app, suppliedComparison_inv_app]

/-- The identity law is an equality of actual natural isomorphisms. -/
theorem suppliedComparison_self (P : ∀ X : C, ProjectiveResolution X) :
    suppliedComparison P P = Iso.refl (suppliedModels P) :=
  Iso.ext (suppliedComparison_self_hom P)

/-- The composition law is an equality of actual natural isomorphisms. -/
theorem suppliedComparison_comp (P Q S : ∀ X : C, ProjectiveResolution X) :
    suppliedComparison P Q ≪≫ suppliedComparison Q S = suppliedComparison P S :=
  Iso.ext (suppliedComparison_comp_hom P Q S)

end CategoryTheory.ProjectiveResolution
