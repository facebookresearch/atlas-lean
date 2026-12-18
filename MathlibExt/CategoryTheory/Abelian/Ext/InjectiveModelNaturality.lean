/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.CategoryTheory.Abelian.Ext.InjectiveCohomologyComposition

/-!
# Source, coefficient and choice maps of supplied injective-model Ext classes

Actual compatible cochain lifts of the supplied injective models retain
the intrinsic source and coefficient maps on Ext. Their original
augmentations give the comparison identities. Different compatible lifts
and identity changes of models retain the same original Ext class.

The proofs use the native injective Ext equivalence and actual cohomology
maps. Only provided injective resolutions and explicit HasExt are needed.
-/

@[expose] public noncomputable section

set_option autoImplicit false

open CategoryTheory CategoryTheory.Abelian
open CochainComplex CochainComplex.HomComplex

namespace CategoryTheory.InjectiveResolution

universe u v w

variable {C : Type u} [Category.{v} C] [Abelian C] [HasExt.{w} C]
  {X X' Y Y' : C} (I : InjectiveResolution X) (J : InjectiveResolution Y) (n : ℕ)

/-- An actual compatible degree-zero model map reads the original intrinsic morphism in Ext. -/
theorem modelExtClass_ofHom {f : X ⟶ Y} (φ : Hom I J f) :
    modelExtClass I J 0 (CohomologyClass.mk (Cocycle.ofHom φ.hom')) = Ext.mk₀ f := by
  have hc := single_comp_modelExtClass I J 0 0 0 rfl
    (I.extEquivCohomologyClass (Ext.mk₀ (𝟙 X)))
    (CohomologyClass.mk (Cocycle.ofHom φ.hom'))
  rw [CohomologyClass.comp_ofHom_right,
    extEquivCohomologyClass_symm_postcomp I J φ] at hc
  simpa only [Equiv.symm_apply_apply, Ext.mk₀_id_comp] using hc

/-- Actual source-model lifts give the original intrinsic pullback of a model Ext class. -/
theorem modelExtClass_precomp (I' : InjectiveResolution X') {f : X' ⟶ X} (φ : Hom I' I f)
    (x : CohomologyClass I.cochainComplex J.cochainComplex (n : ℤ)) :
    modelExtClass I' J n (CohomologyClass.precompMap φ.hom' x) =
      (Ext.mk₀ f).comp (modelExtClass I J n x) (zero_add n) := by
  have hc := congrArg (fun t :
      CohomologyClass I.cochainComplex J.cochainComplex (n : ℤ) →+
        CohomologyClass ((singleFunctor C 0).obj X') J.cochainComplex (n : ℤ) => t x)
    (CohomologyClass.precompMap_comp I'.ι' φ.hom')
  have hd := congrArg (fun t :
      CohomologyClass I.cochainComplex J.cochainComplex (n : ℤ) →+
        CohomologyClass ((singleFunctor C 0).obj X') J.cochainComplex (n : ℤ) => t x)
    (CohomologyClass.precompMap_comp ((singleFunctor C 0).map f) I.ι')
  simp only [AddMonoidHom.comp_apply] at hc hd
  simp only [modelExtClass]
  rw [hc, φ.ι'_comp_hom', ← hd]
  exact extEquivCohomologyClass_symm_precomp J f (CohomologyClass.precompMap I.ι' x)

/-- Actual coefficient-model lifts give the original intrinsic coefficient map on Ext. -/
theorem modelExtClass_postcomp (J' : InjectiveResolution Y') {g : Y ⟶ Y'} (ψ : Hom J J' g)
    (x : CohomologyClass I.cochainComplex J.cochainComplex (n : ℤ)) :
    modelExtClass I J' n (CohomologyClass.postcompMap ψ.hom' x) =
      (modelExtClass I J n x).comp (Ext.mk₀ g) (add_zero n) := by
  have hc := congrArg (fun t :
      CohomologyClass I.cochainComplex J.cochainComplex (n : ℤ) →+
        CohomologyClass ((singleFunctor C 0).obj X) J'.cochainComplex (n : ℤ) => t x)
    (CohomologyClass.precompMap_postcompMap I.ι' ψ.hom')
  simp only [AddMonoidHom.comp_apply] at hc
  simp only [modelExtClass]
  rw [← hc]
  exact extEquivCohomologyClass_symm_postcomp J J' ψ (CohomologyClass.precompMap I.ι' x)

/-- Every actual identity source-model lift retains the original native Ext class. -/
theorem modelExtClass_identity_source (I' : InjectiveResolution X) (φ : Hom I' I (𝟙 X))
    (x : CohomologyClass I.cochainComplex J.cochainComplex (n : ℤ)) :
    modelExtClass I' J n (CohomologyClass.precompMap φ.hom' x) = modelExtClass I J n x := by
  simpa only [Ext.mk₀_id_comp] using modelExtClass_precomp I J n I' φ x

/-- Every actual identity coefficient-model lift retains the original native Ext class. -/
theorem modelExtClass_identity_coefficient (J' : InjectiveResolution Y) (ψ : Hom J J' (𝟙 Y))
    (x : CohomologyClass I.cochainComplex J.cochainComplex (n : ℤ)) :
    modelExtClass I J' n (CohomologyClass.postcompMap ψ.hom' x) = modelExtClass I J n x := by
  simpa only [Ext.comp_mk₀_id] using modelExtClass_postcomp I J n J' ψ x

/-- Actual identity lifts in both supplied injective models retain the same original class. -/
theorem modelExtClass_identity_both (I' : InjectiveResolution X) (J' : InjectiveResolution Y)
    (φ : Hom I' I (𝟙 X)) (ψ : Hom J J' (𝟙 Y))
    (x : CohomologyClass I.cochainComplex J.cochainComplex (n : ℤ)) :
    modelExtClass I' J' n
      (CohomologyClass.postcompMap ψ.hom' (CohomologyClass.precompMap φ.hom' x)) =
        modelExtClass I J n x := by
  rw [modelExtClass_identity_coefficient, modelExtClass_identity_source]

/-- Compatible lifts of the same source arrow have the same original model Ext reader. -/
theorem modelExtClass_same_source_lift (I' : InjectiveResolution X') {f : X' ⟶ X}
    (φ φ' : Hom I' I f) (x : CohomologyClass I.cochainComplex J.cochainComplex (n : ℤ)) :
    modelExtClass I' J n (CohomologyClass.precompMap φ.hom' x) =
      modelExtClass I' J n (CohomologyClass.precompMap φ'.hom' x) := by
  rw [modelExtClass_precomp, modelExtClass_precomp]

/-- Compatible lifts of the same coefficient arrow have the same original model Ext reader. -/
theorem modelExtClass_same_coefficient_lift (J' : InjectiveResolution Y') {g : Y ⟶ Y'}
    (ψ ψ' : Hom J J' g) (x : CohomologyClass I.cochainComplex J.cochainComplex (n : ℤ)) :
    modelExtClass I J' n (CohomologyClass.postcompMap ψ.hom' x) =
      modelExtClass I J' n (CohomologyClass.postcompMap ψ'.hom' x) := by
  rw [modelExtClass_postcomp, modelExtClass_postcomp]

end CategoryTheory.InjectiveResolution
