/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.CategoryTheory.Abelian.Ext.MixedResolutionClass
public import MathlibExt.CategoryTheory.Abelian.Ext.ResolutionSingleCocycle
public import MathlibExt.CategoryTheory.Abelian.Ext.InjectiveSingleCocycle

/-!
# Original single-cocycle ExtMk representatives of a given mixed cocycle

A native mixed cocycle is supplied before any Ext value is read.
Its projective and injective augmentation charts give actual original
single-model cocycles. Their existing native degree-arrow readers and
ExtMk constructors give the same intrinsic mixed Ext class.

Every given mixed cocycle admits both such representatives. Its mixed
Ext value vanishes exactly when the original cocycle is a native
coboundary. No cohomology model or Ext constructor is replaced.
-/

@[expose] public noncomputable section

set_option autoImplicit false

open CategoryTheory CategoryTheory.Abelian
open CochainComplex CochainComplex.HomComplex

namespace CategoryTheory.ProjectiveResolution

universe u v w

variable {C : Type u} [Category.{v} C] [Abelian C] [HasExt.{w} C]
  {X Y : C} (P : ProjectiveResolution X) (I : InjectiveResolution Y) (n : ℕ)

/-- An original projective cocycle retains its native ExtMk through the mixed augmentation. -/
theorem mixedExtClass_projective_cocycle
    (z : Cocycle P.cochainComplex ((singleFunctor C 0).obj Y) (n : ℤ)) :
    mixedExtClass P I n (CohomologyClass.mk (z.postcomp I.ι')) =
      P.extMk (singleCocycleArrow P n z) (n + 1) rfl (singleCocycleArrow_closed P n z) := by
  rw [← CohomologyClass.postcompMap_mk, mixedExtClass_projective_augmentation,
    extMk_singleCocycle_eq]

/-- An original injective cocycle retains its native ExtMk through the actual mixed augmentation. -/
theorem mixedExtClass_injective_cocycle
    (z : Cocycle ((singleFunctor C 0).obj X) I.cochainComplex (n : ℤ)) :
    mixedExtClass P I n (CohomologyClass.mk (z.precomp P.π')) =
      I.extMk (InjectiveResolution.singleCocycleArrow I n z) (n + 1) rfl
        (InjectiveResolution.singleCocycleArrow_closed I n z) := by
  rw [← CohomologyClass.precompMap_mk, mixedExtClass_injective_augmentation,
    InjectiveResolution.extMk_singleCocycle_eq]

/-- Every given mixed cocycle has an actual projective single-cocycle ExtMk representative. -/
theorem exists_projective_cocycle_for_mixed
    (z : Cocycle P.cochainComplex I.cochainComplex (n : ℤ)) :
    ∃ x : Cocycle P.cochainComplex ((singleFunctor C 0).obj Y) (n : ℤ),
      CohomologyClass.postcompMap I.ι' (CohomologyClass.mk x) = CohomologyClass.mk z ∧
      P.extMk (singleCocycleArrow P n x) (n + 1) rfl (singleCocycleArrow_closed P n x) =
        mixedExtClass P I n (CohomologyClass.mk z) := by
  obtain ⟨x, hx⟩ := (P.extEquivCohomologyClass
    (mixedExtClass P I n (CohomologyClass.mk z))).mk_surjective
  refine ⟨x, ?_, ?_⟩
  · rw [hx]
    exact mixedExtClass_projective_read P I n (CohomologyClass.mk z)
  · rw [extMk_singleCocycle_eq, hx, Equiv.symm_apply_apply]

/-- Every given mixed cocycle has an actual injective single-cocycle ExtMk representative. -/
theorem exists_injective_cocycle_for_mixed
    (z : Cocycle P.cochainComplex I.cochainComplex (n : ℤ)) :
    ∃ y : Cocycle ((singleFunctor C 0).obj X) I.cochainComplex (n : ℤ),
      CohomologyClass.precompMap P.π' (CohomologyClass.mk y) = CohomologyClass.mk z ∧
      I.extMk (InjectiveResolution.singleCocycleArrow I n y) (n + 1) rfl
        (InjectiveResolution.singleCocycleArrow_closed I n y) =
          mixedExtClass P I n (CohomologyClass.mk z) := by
  obtain ⟨y, hy⟩ := (I.extEquivCohomologyClass
    (mixedExtClass P I n (CohomologyClass.mk z))).mk_surjective
  refine ⟨y, ?_, ?_⟩
  · rw [hy]
    exact mixedExtClass_injective_read P I n (CohomologyClass.mk z)
  · rw [InjectiveResolution.extMk_singleCocycle_eq, hy, Equiv.symm_apply_apply]

/-- A mixed cocycle is a native coboundary exactly when its intrinsic Ext reader is zero. -/
theorem mixedExtClass_mk_eq_zero_iff
    (z : Cocycle P.cochainComplex I.cochainComplex (n : ℤ)) :
    mixedExtClass P I n (CohomologyClass.mk z) = 0 ↔
      z ∈ coboundaries P.cochainComplex I.cochainComplex (n : ℤ) := by
  rw [mixedExtClass_eq_zero_iff, CohomologyClass.mk_eq_zero_iff]

end CategoryTheory.ProjectiveResolution
