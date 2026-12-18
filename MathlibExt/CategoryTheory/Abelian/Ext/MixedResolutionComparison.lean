/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.CategoryTheory.Abelian.Ext.MixedResolutionNaturality

/-!
# Independence and bijectivity of actual mixed-model comparison maps

Different integer-indexed comparison maps over the same original arrow
induce the same map on mixed cohomology classes. Actual identity comparison
maps between supplied models act bijectively. These conclusions follow
from the proved mixed Ext reader and intrinsic naturality; no comparison
isomorphism or global enough-object condition is assumed.
-/

@[expose] public noncomputable section

set_option autoImplicit false

open CategoryTheory CategoryTheory.Abelian
open CochainComplex CochainComplex.HomComplex

namespace CategoryTheory.ProjectiveResolution

universe u v w

variable {C : Type u} [Category.{v} C] [Abelian C] [HasExt.{w} C]
  {X X' Y Y' : C} (P : ProjectiveResolution X) (I : InjectiveResolution Y) (n : ℕ)

/-- Actual projective comparison maps over the same source arrow induce the same mixed class. -/
theorem mixedPrecomp_eq_of_same_augmentation (P' : ProjectiveResolution X') (f : X' ⟶ X)
    (φ φ' : P'.cochainComplex ⟶ P.cochainComplex)
    (hφ : φ ≫ P.π' = P'.π' ≫ (singleFunctor C 0).map f)
    (hφ' : φ' ≫ P.π' = P'.π' ≫ (singleFunctor C 0).map f)
    (z : CohomologyClass P.cochainComplex I.cochainComplex (n : ℤ)) :
    CohomologyClass.precompMap φ z = CohomologyClass.precompMap φ' z := by
  apply mixedExtClass_injective P' I n
  rw [mixedExtClass_precomp P I n P' f φ hφ, mixedExtClass_precomp P I n P' f φ' hφ']

/-- Actual injective comparison maps over the same coefficient arrow induce the same mixed class. -/
theorem mixedPostcomp_eq_of_same_augmentation (J : InjectiveResolution Y') (g : Y ⟶ Y')
    (ψ ψ' : I.cochainComplex ⟶ J.cochainComplex)
    (hψ : I.ι' ≫ ψ = (singleFunctor C 0).map g ≫ J.ι')
    (hψ' : I.ι' ≫ ψ' = (singleFunctor C 0).map g ≫ J.ι')
    (z : CohomologyClass P.cochainComplex I.cochainComplex (n : ℤ)) :
    CohomologyClass.postcompMap ψ z = CohomologyClass.postcompMap ψ' z := by
  apply mixedExtClass_injective P J n
  rw [mixedExtClass_postcomp P I n J g ψ hψ, mixedExtClass_postcomp P I n J g ψ' hψ']

/-- Every actual identity projective comparison gives a bijection of supplied mixed classes. -/
theorem mixedPrecomp_identity_bijective (P' : ProjectiveResolution X)
    (φ : P'.cochainComplex ⟶ P.cochainComplex) (hφ : φ ≫ P.π' = P'.π') :
    Function.Bijective (CohomologyClass.precompMap φ :
      CohomologyClass P.cochainComplex I.cochainComplex (n : ℤ) →
        CohomologyClass P'.cochainComplex I.cochainComplex (n : ℤ)) := by
  have hf : φ ≫ P.π' = P'.π' ≫ (singleFunctor C 0).map (𝟙 X) := by
    simpa only [Functor.map_id, Category.comp_id] using hφ
  have hr (z : CohomologyClass P.cochainComplex I.cochainComplex (n : ℤ)) :
      mixedExtClass P' I n (CohomologyClass.precompMap φ z) = mixedExtClass P I n z := by
    simpa only [Ext.mk₀_id_comp] using mixedExtClass_precomp P I n P' (𝟙 X) φ hf z
  constructor
  · intro z z' h
    apply mixedExtClass_injective P I n
    simpa only [hr] using congrArg (mixedExtClass P' I n) h
  · intro z'
    obtain ⟨z, hz⟩ := mixedExtClass_surjective P I n (mixedExtClass P' I n z')
    refine ⟨z, mixedExtClass_injective P' I n ?_⟩
    rw [hr, hz]

/-- Every actual identity injective comparison gives a bijection of supplied mixed classes. -/
theorem mixedPostcomp_identity_bijective (J : InjectiveResolution Y)
    (ψ : I.cochainComplex ⟶ J.cochainComplex) (hψ : I.ι' ≫ ψ = J.ι') :
    Function.Bijective (CohomologyClass.postcompMap ψ :
      CohomologyClass P.cochainComplex I.cochainComplex (n : ℤ) →
        CohomologyClass P.cochainComplex J.cochainComplex (n : ℤ)) := by
  have hg : I.ι' ≫ ψ = (singleFunctor C 0).map (𝟙 Y) ≫ J.ι' := by
    simpa only [Functor.map_id, Category.id_comp] using hψ
  have hr (z : CohomologyClass P.cochainComplex I.cochainComplex (n : ℤ)) :
      mixedExtClass P J n (CohomologyClass.postcompMap ψ z) = mixedExtClass P I n z := by
    simpa only [Ext.comp_mk₀_id] using mixedExtClass_postcomp P I n J (𝟙 Y) ψ hg z
  constructor
  · intro z z' h
    apply mixedExtClass_injective P I n
    simpa only [hr] using congrArg (mixedExtClass P J n) h
  · intro z'
    obtain ⟨z, hz⟩ := mixedExtClass_surjective P I n (mixedExtClass P J n z')
    refine ⟨z, mixedExtClass_injective P J n ?_⟩
    rw [hr, hz]

end CategoryTheory.ProjectiveResolution
