/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.CategoryTheory.Abelian.Ext.ProjectiveInjectiveComparison
public import MathlibExt.CategoryTheory.Abelian.Ext.ResolutionCohomologyComposition

/-!
# Native maps and products across provided projective and injective models

The actual mixed-model comparison commutes with original source and
coefficient arrows through compatible native lifts. Identity changes of
the supplied models retain the same comparison. Native projective
cohomology products have the same original injective Ext reader.

Every native projective single-coefficient cocycle has an actual
single-source injective representative of the same ExtMk class. Its
mixed augmentation square is derived from the original models, without
assuming a desired comparison equality or global enough-object condition.
-/

@[expose] public noncomputable section

set_option autoImplicit false

open CategoryTheory CategoryTheory.Abelian
open CochainComplex CochainComplex.HomComplex

namespace CategoryTheory.ProjectiveResolution

universe u v w

variable {C : Type u} [Category.{v} C] [Abelian C] [HasExt.{w} C]
  {X X' Y Y' Z : C} (P : ProjectiveResolution X) (I : InjectiveResolution Y) (n : ℕ)

/-- Compatible projective source lifts commute with the actual injective model comparison. -/
theorem cohomologyToInjective_precomp (P' : ProjectiveResolution X') {f : X' ⟶ X}
    (φ : Hom P' P f)
    (x : CohomologyClass P.cochainComplex ((singleFunctor C 0).obj Y) (n : ℤ)) :
    P'.cohomologyToInjective I n (CohomologyClass.precompMap φ.hom' x) =
      CohomologyClass.precompMap ((singleFunctor C 0).map f) (P.cohomologyToInjective I n x) := by
  apply I.extEquivCohomologyClass.symm.injective
  rw [cohomologyToInjective_ext_read,
    InjectiveResolution.extEquivCohomologyClass_symm_precomp,
    extEquivCohomologyClass_symm_precomp, cohomologyToInjective_ext_read]

/-- Compatible injective coefficient lifts commute with the actual projective model comparison. -/
theorem cohomologyToInjective_postcomp (J : InjectiveResolution Y') {g : Y ⟶ Y'}
    (ψ : InjectiveResolution.Hom I J g)
    (x : CohomologyClass P.cochainComplex ((singleFunctor C 0).obj Y) (n : ℤ)) :
    P.cohomologyToInjective J n (CohomologyClass.postcompMap ((singleFunctor C 0).map g) x) =
      CohomologyClass.postcompMap ψ.hom' (P.cohomologyToInjective I n x) := by
  apply J.extEquivCohomologyClass.symm.injective
  rw [cohomologyToInjective_ext_read,
    InjectiveResolution.extEquivCohomologyClass_symm_postcomp,
    extEquivCohomologyClass_symm_postcomp, cohomologyToInjective_ext_read]

/-- Every actual identity projective source lift retains the same injective comparison. -/
theorem cohomologyToInjective_identity_projective (P' : ProjectiveResolution X)
    (φ : Hom P' P (𝟙 X))
    (x : CohomologyClass P.cochainComplex ((singleFunctor C 0).obj Y) (n : ℤ)) :
    P'.cohomologyToInjective I n (CohomologyClass.precompMap φ.hom' x) =
      P.cohomologyToInjective I n x := by
  simpa only [Functor.map_id, CohomologyClass.precompMap_id, AddMonoidHom.id_apply] using
    cohomologyToInjective_precomp P I n P' φ x

/-- Every actual identity injective coefficient lift retains the same supplied-model comparison. -/
theorem cohomologyToInjective_identity_injective (J : InjectiveResolution Y)
    (ψ : InjectiveResolution.Hom I J (𝟙 Y))
    (x : CohomologyClass P.cochainComplex ((singleFunctor C 0).obj Y) (n : ℤ)) :
    P.cohomologyToInjective J n x =
      CohomologyClass.postcompMap ψ.hom' (P.cohomologyToInjective I n x) := by
  simpa only [Functor.map_id, CohomologyClass.postcompMap_id, AddMonoidHom.id_apply] using
    cohomologyToInjective_postcomp P I n J ψ x

/-- Original native projective cohomology products have exactly the supplied injective Ext reader. -/
theorem cohomologyToInjective_comp (Q : ProjectiveResolution Y) (J : InjectiveResolution Z)
    (m p : ℕ) (h : n + m = p)
    (x : CohomologyClass P.cochainComplex Q.cochainComplex (n : ℤ))
    (y : CohomologyClass Q.cochainComplex ((singleFunctor C 0).obj Z) (m : ℤ)) :
    P.cohomologyToInjective J p (CohomologyClass.comp x y (by exact_mod_cast h)) =
      J.extEquivCohomologyClass
        ((modelExtClass P Q n x).comp (Q.extEquivCohomologyClass.symm y) h) := by
  letI := HasDerivedCategory.standard C
  change J.extEquivCohomologyClass
      (P.extEquivCohomologyClass.symm (CohomologyClass.comp x y (by exact_mod_cast h))) = _
  rw [modelExtClass_comp_single]

/-- An original projective cocycle has an actual injective single-source representative and square. -/
theorem exists_singleCocycle_injective
    (z : Cocycle P.cochainComplex ((singleFunctor C 0).obj Y) (n : ℤ)) :
    ∃ z' : Cocycle ((singleFunctor C 0).obj X) I.cochainComplex (n : ℤ),
      CohomologyClass.postcompMap I.ι' (CohomologyClass.mk z) =
        CohomologyClass.precompMap P.π' (CohomologyClass.mk z') ∧
      I.extMk (InjectiveResolution.singleCocycleArrow I n z') (n + 1) rfl
        (InjectiveResolution.singleCocycleArrow_closed I n z') =
      P.extMk (singleCocycleArrow P n z) (n + 1) rfl (singleCocycleArrow_closed P n z) := by
  obtain ⟨z', hz'⟩ := (P.cohomologyToInjective I n (CohomologyClass.mk z)).mk_surjective
  refine ⟨z', ?_, ?_⟩
  · rw [hz']
    exact cohomologyToInjective_augmentations P I n (CohomologyClass.mk z)
  · rw [InjectiveResolution.extMk_singleCocycle_eq, hz', extMk_singleCocycle_eq]
    exact cohomologyToInjective_ext_read P I n (CohomologyClass.mk z)

end CategoryTheory.ProjectiveResolution
