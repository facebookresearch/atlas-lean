/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.CategoryTheory.Abelian.Ext.ResolutionCohomologyComposition

/-!
# Actual source, coefficient and choice maps of projective-model Ext classes

The original native model-class reader is natural in both specified
projective resolutions. A compatible source lift acts contravariantly
through its actual cochain map. A compatible coefficient-resolution lift
acts covariantly through its actual cochain map and augmentation.

Native identity lifts and different compatible lifts of the same original
arrow preserve the same Ext class. Every degree and original projective
model is retained, without a prescribed model-comparison equality.
-/

@[expose] public noncomputable section

set_option autoImplicit false

open CategoryTheory CategoryTheory.Abelian
open CochainComplex CochainComplex.HomComplex

namespace CategoryTheory.ProjectiveResolution

universe u v w

variable {C : Type u} [Category.{v} C] [Abelian C] [HasExt.{w} C]
  {X X' Y Y' : C} (P : ProjectiveResolution X) (Q : ProjectiveResolution Y) (n : ℕ)

/-- Actual source lifts act on the native model class by the original intrinsic pullback. -/
theorem modelExtClass_precomp (P' : ProjectiveResolution X') {f : X' ⟶ X} (φ : Hom P' P f)
    (x : CohomologyClass P.cochainComplex Q.cochainComplex (n : ℤ)) :
    modelExtClass P' Q n (CohomologyClass.precompMap φ.hom' x) =
      (Ext.mk₀ f).comp (modelExtClass P Q n x) (zero_add n) := by
  have hc := congrArg (fun t :
      CohomologyClass P.cochainComplex Q.cochainComplex (n : ℤ) →+
        CohomologyClass P'.cochainComplex ((singleFunctor C 0).obj Y) (n : ℤ) => t x)
    (CohomologyClass.precompMap_postcompMap φ.hom' Q.π')
  simp only [AddMonoidHom.comp_apply] at hc
  simp only [modelExtClass]
  rw [hc]
  exact extEquivCohomologyClass_symm_precomp P' P n φ
    (CohomologyClass.postcompMap Q.π' x)

/-- Actual coefficient lifts act on the native model class by its original coefficient. -/
theorem modelExtClass_postcomp (Q' : ProjectiveResolution Y') {g : Y ⟶ Y'} (ψ : Hom Q Q' g)
    (x : CohomologyClass P.cochainComplex Q.cochainComplex (n : ℤ)) :
    modelExtClass P Q' n (CohomologyClass.postcompMap ψ.hom' x) =
      (modelExtClass P Q n x).comp (Ext.mk₀ g) (add_zero n) := by
  have hc := congrArg (fun t :
      CohomologyClass P.cochainComplex Q.cochainComplex (n : ℤ) →+
        CohomologyClass P.cochainComplex ((singleFunctor C 0).obj Y') (n : ℤ) => t x)
    (CohomologyClass.postcompMap_comp ψ.hom' Q'.π')
  have hd := congrArg (fun t :
      CohomologyClass P.cochainComplex Q.cochainComplex (n : ℤ) →+
        CohomologyClass P.cochainComplex ((singleFunctor C 0).obj Y') (n : ℤ) => t x)
    (CohomologyClass.postcompMap_comp Q.π' ((singleFunctor C 0).map g))
  simp only [AddMonoidHom.comp_apply] at hc hd
  simp only [modelExtClass]
  rw [hc, ψ.hom'_comp_π', ← hd]
  exact extEquivCohomologyClass_symm_postcomp P n g (CohomologyClass.postcompMap Q.π' x)

/-- Every actual identity source lift keeps the original model Ext class. -/
theorem modelExtClass_identity_source (P' : ProjectiveResolution X) (φ : Hom P' P (𝟙 X))
    (x : CohomologyClass P.cochainComplex Q.cochainComplex (n : ℤ)) :
    modelExtClass P' Q n (CohomologyClass.precompMap φ.hom' x) = modelExtClass P Q n x := by
  simpa only [Ext.mk₀_id_comp] using modelExtClass_precomp P Q n P' φ x

/-- Every actual identity coefficient lift keeps the original model Ext class. -/
theorem modelExtClass_identity_coefficient (Q' : ProjectiveResolution Y)
    (ψ : Hom Q Q' (𝟙 Y)) (x : CohomologyClass P.cochainComplex Q.cochainComplex (n : ℤ)) :
    modelExtClass P Q' n (CohomologyClass.postcompMap ψ.hom' x) = modelExtClass P Q n x := by
  simpa only [Ext.comp_mk₀_id] using modelExtClass_postcomp P Q n Q' ψ x

/-- Actual identity lifts in both original projective variables retain the same Ext class. -/
theorem modelExtClass_identity_both (P' : ProjectiveResolution X) (Q' : ProjectiveResolution Y)
    (φ : Hom P' P (𝟙 X)) (ψ : Hom Q Q' (𝟙 Y))
    (x : CohomologyClass P.cochainComplex Q.cochainComplex (n : ℤ)) :
    modelExtClass P' Q' n
        (CohomologyClass.postcompMap ψ.hom' (CohomologyClass.precompMap φ.hom' x)) =
      modelExtClass P Q n x := by
  rw [modelExtClass_identity_coefficient, modelExtClass_identity_source]

/-- Different compatible source lifts of the same original arrow have the same model Ext reader. -/
theorem modelExtClass_same_source_lift (P' : ProjectiveResolution X') {f : X' ⟶ X}
    (φ φ' : Hom P' P f) (x : CohomologyClass P.cochainComplex Q.cochainComplex (n : ℤ)) :
    modelExtClass P' Q n (CohomologyClass.precompMap φ.hom' x) =
      modelExtClass P' Q n (CohomologyClass.precompMap φ'.hom' x) := by
  rw [modelExtClass_precomp, modelExtClass_precomp]

/-- Different compatible coefficient lifts of the same original arrow have the same Ext reader. -/
theorem modelExtClass_same_coefficient_lift (Q' : ProjectiveResolution Y') {g : Y ⟶ Y'}
    (ψ ψ' : Hom Q Q' g) (x : CohomologyClass P.cochainComplex Q.cochainComplex (n : ℤ)) :
    modelExtClass P Q' n (CohomologyClass.postcompMap ψ.hom' x) =
      modelExtClass P Q' n (CohomologyClass.postcompMap ψ'.hom' x) := by
  rw [modelExtClass_postcomp, modelExtClass_postcomp]

/-- An actual native source lift retains the original cocycle representative of the model class. -/
theorem modelExtClass_precomp_mk (P' : ProjectiveResolution X') {f : X' ⟶ X} (φ : Hom P' P f)
    (x : Cocycle P.cochainComplex Q.cochainComplex (n : ℤ)) :
    modelExtClass P' Q n (CohomologyClass.mk (x.precomp φ.hom')) =
      (Ext.mk₀ f).comp (modelExtClass P Q n (CohomologyClass.mk x)) (zero_add n) := by
  simpa only [CohomologyClass.precompMap_mk] using
    modelExtClass_precomp P Q n P' φ (CohomologyClass.mk x)

/-- An actual native coefficient lift retains the original model cocycle representative. -/
theorem modelExtClass_postcomp_mk (Q' : ProjectiveResolution Y') {g : Y ⟶ Y'} (ψ : Hom Q Q' g)
    (x : Cocycle P.cochainComplex Q.cochainComplex (n : ℤ)) :
    modelExtClass P Q' n (CohomologyClass.mk (x.postcomp ψ.hom')) =
      (modelExtClass P Q n (CohomologyClass.mk x)).comp (Ext.mk₀ g) (add_zero n) := by
  simpa only [CohomologyClass.postcompMap_mk] using
    modelExtClass_postcomp P Q n Q' ψ (CohomologyClass.mk x)

end CategoryTheory.ProjectiveResolution
