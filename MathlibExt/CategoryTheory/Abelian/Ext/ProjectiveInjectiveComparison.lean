/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.CategoryTheory.Abelian.Ext.InjectiveCohomologyNaturality
public import MathlibExt.CategoryTheory.Abelian.Ext.ResolvedCohomologyFaithfulness
public import MathlibExt.CategoryTheory.Abelian.Ext.ResolutionCocycleReaders

/-!
# Actual cohomology comparison of supplied projective and injective resolutions

The two native additive Ext/cohomology equivalences give maps between
the actual projective single-coefficient and injective single-source
classes. Their native inverse identities and original Ext readers agree.

The comparison has an actual mixed-complex square: postcomposition by
the injective augmentation equals precomposition by the projective
augmentation. Faithfulness follows from the provided K-projective model.
Only Abelian C, explicit HasExt and the supplied models are used; no
global enough-projectives/injectives condition or new equivalence is added.
-/

@[expose] public noncomputable section

set_option autoImplicit false

open CategoryTheory CategoryTheory.Abelian CategoryTheory.Limits
open CochainComplex CochainComplex.HomComplex

namespace CategoryTheory

universe u v w

variable {C : Type u} [Category.{v} C] [Abelian C] [HasExt.{w} C]
  {X Y : C} (P : ProjectiveResolution X) (I : InjectiveResolution Y) (n : ℕ)

/-- The actual native projective class read in the native supplied injective model. -/
def ProjectiveResolution.cohomologyToInjective :
    CohomologyClass P.cochainComplex ((singleFunctor C 0).obj Y) (n : ℤ) →+
      CohomologyClass ((singleFunctor C 0).obj X) I.cochainComplex (n : ℤ) :=
  I.extAddEquivCohomologyClass.toAddMonoidHom.comp
    P.extAddEquivCohomologyClass.symm.toAddMonoidHom

/-- The actual native injective class read in the native supplied projective model. -/
def InjectiveResolution.cohomologyToProjective (I : InjectiveResolution Y)
    (P : ProjectiveResolution X) (n : ℕ) :
    CohomologyClass ((singleFunctor C 0).obj X) I.cochainComplex (n : ℤ) →+
      CohomologyClass P.cochainComplex ((singleFunctor C 0).obj Y) (n : ℤ) :=
  P.extAddEquivCohomologyClass.toAddMonoidHom.comp
    I.extAddEquivCohomologyClass.symm.toAddMonoidHom

/-- The supplied projective and injective readers retain the same original Ext class. -/
theorem ProjectiveResolution.cohomologyToInjective_ext_read
    (x : CohomologyClass P.cochainComplex ((singleFunctor C 0).obj Y) (n : ℤ)) :
    I.extEquivCohomologyClass.symm (P.cohomologyToInjective I n x) =
      P.extEquivCohomologyClass.symm x := by
  change I.extEquivCohomologyClass.symm
    (I.extEquivCohomologyClass (P.extEquivCohomologyClass.symm x)) = _
  exact I.extEquivCohomologyClass.symm_apply_apply _

/-- The reverse supplied-model comparison has the same original native Ext reader. -/
theorem InjectiveResolution.cohomologyToProjective_ext_read (I : InjectiveResolution Y)
    (P : ProjectiveResolution X) (n : ℕ)
    (x : CohomologyClass ((singleFunctor C 0).obj X) I.cochainComplex (n : ℤ)) :
    P.extEquivCohomologyClass.symm (I.cohomologyToProjective P n x) =
      I.extEquivCohomologyClass.symm x := by
  change P.extEquivCohomologyClass.symm
    (P.extEquivCohomologyClass (I.extEquivCohomologyClass.symm x)) = _
  exact P.extEquivCohomologyClass.symm_apply_apply _

/-- The two actual native model maps have their original projective inverse identity. -/
theorem ProjectiveResolution.cohomologyToInjective_toProjective
    (x : CohomologyClass P.cochainComplex ((singleFunctor C 0).obj Y) (n : ℤ)) :
    I.cohomologyToProjective P n (P.cohomologyToInjective I n x) = x := by
  change P.extEquivCohomologyClass
    (I.extEquivCohomologyClass.symm (I.extEquivCohomologyClass
      (P.extEquivCohomologyClass.symm x))) = x
  rw [Equiv.symm_apply_apply, Equiv.apply_symm_apply]

/-- The two actual native model maps have their original injective inverse identity. -/
theorem InjectiveResolution.cohomologyToProjective_toInjective (I : InjectiveResolution Y)
    (P : ProjectiveResolution X) (n : ℕ)
    (x : CohomologyClass ((singleFunctor C 0).obj X) I.cochainComplex (n : ℤ)) :
    P.cohomologyToInjective I n (I.cohomologyToProjective P n x) = x := by
  change I.extEquivCohomologyClass
    (P.extEquivCohomologyClass.symm (P.extEquivCohomologyClass
      (I.extEquivCohomologyClass.symm x))) = x
  rw [Equiv.symm_apply_apply, Equiv.apply_symm_apply]

/-- The actual projective/injective comparison commutes with the two original augmentations. -/
theorem ProjectiveResolution.cohomologyToInjective_augmentations
    (x : CohomologyClass P.cochainComplex ((singleFunctor C 0).obj Y) (n : ℤ)) :
    CohomologyClass.postcompMap I.ι' x =
      CohomologyClass.precompMap P.π' (P.cohomologyToInjective I n x) := by
  letI := HasDerivedCategory.standard C
  apply CohomologyClass.toShiftedHom_injective_of_isKProjective
    P.cochainComplex I.cochainComplex (n : ℤ)
  rw [CohomologyClass.toShiftedHom_postcompMap, CohomologyClass.toShiftedHom_precompMap]
  change x.toShiftedHom ≫ (DerivedCategory.Q.map I.ι')⟦(n : ℤ)⟧' =
    DerivedCategory.Q.map P.π' ≫
      (I.extEquivCohomologyClass (P.extEquivCohomologyClass.symm x)).toShiftedHom
  rw [InjectiveResolution.extEquivCohomologyClass_toShiftedHom, ← Category.assoc,
    ProjectiveResolution.extEquivCohomologyClass_symm_after_augmentation]

/-- The reverse actual model comparison has the same mixed augmentation square. -/
theorem InjectiveResolution.cohomologyToProjective_augmentations (I : InjectiveResolution Y)
    (P : ProjectiveResolution X) (n : ℕ)
    (y : CohomologyClass ((singleFunctor C 0).obj X) I.cochainComplex (n : ℤ)) :
    CohomologyClass.postcompMap I.ι' (I.cohomologyToProjective P n y) =
      CohomologyClass.precompMap P.π' y := by
  simpa only [InjectiveResolution.cohomologyToProjective_toInjective] using
    ProjectiveResolution.cohomologyToInjective_augmentations P I n
      (I.cohomologyToProjective P n y)

/-- An actual mixed cohomology square identifies the original native Ext classes. -/
theorem ProjectiveResolution.ext_read_eq_injective_of_augmentation_square
    (x : CohomologyClass P.cochainComplex ((singleFunctor C 0).obj Y) (n : ℤ))
    (y : CohomologyClass ((singleFunctor C 0).obj X) I.cochainComplex (n : ℤ))
    (h : CohomologyClass.postcompMap I.ι' x = CohomologyClass.precompMap P.π' y) :
    P.extEquivCohomologyClass.symm x = I.extEquivCohomologyClass.symm y := by
  letI := HasDerivedCategory.standard C
  have hs := congrArg CohomologyClass.toShiftedHom h
  rw [CohomologyClass.toShiftedHom_postcompMap, CohomologyClass.toShiftedHom_precompMap] at hs
  apply Ext.homEquiv.injective
  rw [← cancel_epi (DerivedCategory.Q.map P.π'),
    ← cancel_mono ((DerivedCategory.Q.map I.ι')⟦(n : ℤ)⟧')]
  have hp := congrArg (fun f => f ≫ (DerivedCategory.Q.map I.ι')⟦(n : ℤ)⟧')
    (ProjectiveResolution.extEquivCohomologyClass_symm_after_augmentation P n x)
  have hi := congrArg (fun f => DerivedCategory.Q.map P.π' ≫ f)
    (InjectiveResolution.extEquivCohomologyClass_symm_after_augmentation I n y)
  simpa only [Category.assoc] using hp.trans (hs.trans hi.symm)

/-- The actual mixed augmentation square uniquely characterizes the supplied-model comparison. -/
theorem ProjectiveResolution.cohomologyToInjective_eq_iff_augmentations
    (x : CohomologyClass P.cochainComplex ((singleFunctor C 0).obj Y) (n : ℤ))
    (y : CohomologyClass ((singleFunctor C 0).obj X) I.cochainComplex (n : ℤ)) :
    P.cohomologyToInjective I n x = y ↔
      CohomologyClass.postcompMap I.ι' x = CohomologyClass.precompMap P.π' y := by
  constructor
  · intro h
    rw [← h]
    exact ProjectiveResolution.cohomologyToInjective_augmentations P I n x
  · intro h
    apply I.extEquivCohomologyClass.symm.injective
    rw [ProjectiveResolution.cohomologyToInjective_ext_read]
    exact ProjectiveResolution.ext_read_eq_injective_of_augmentation_square P I n x y h

end CategoryTheory
