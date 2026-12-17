/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.CategoryTheory.Abelian.Ext.ProjectiveInjectiveComparison
public import MathlibExt.CategoryTheory.Abelian.Ext.ResolvedCohomologyQuasiIso

/-!
# Native Ext readers of arbitrary supplied mixed-resolution classes

A class in Hom(P,I) is given before its Ext reader, with P a supplied
projective resolution of X and I a supplied injective resolution of Y.
The actual map induced by the injective augmentation is bijective from
the K-projective source. Its unique original projective class is read by
the existing native projective Ext equivalence.

The resulting additive reader is bijective. Both original augmentations
compute it, and the native mixed augmentation square identifies its two
single-model readers. Only Abelian C, explicit HasExt and the supplied
models are used. Derived roofs retain an independent derived universe.
-/

@[expose] public noncomputable section

set_option autoImplicit false

open CategoryTheory CategoryTheory.Abelian CategoryTheory.Limits
open CochainComplex CochainComplex.HomComplex

namespace CategoryTheory.ProjectiveResolution

universe u v w t

variable {C : Type u} [Category.{v} C] [Abelian C] [HasExt.{w} C]
  {X Y : C} (P : ProjectiveResolution X) (I : InjectiveResolution Y) (n : ℕ)

private def originalProjectiveClass
    (z : CohomologyClass P.cochainComplex I.cochainComplex (n : ℤ)) :
    CohomologyClass P.cochainComplex ((singleFunctor C 0).obj Y) (n : ℤ) :=
  Classical.choose ((CohomologyClass.postcompMap_bijective_of_isKProjective
    (F := P.cochainComplex) (n : ℤ) I.ι').surjective z)

private theorem originalProjectiveClass_augmentation
    (z : CohomologyClass P.cochainComplex I.cochainComplex (n : ℤ)) :
    CohomologyClass.postcompMap I.ι' (originalProjectiveClass P I n z) = z :=
  Classical.choose_spec ((CohomologyClass.postcompMap_bijective_of_isKProjective
    (F := P.cochainComplex) (n : ℤ) I.ι').surjective z)

private theorem originalProjectiveClass_postcomp
    (x : CohomologyClass P.cochainComplex ((singleFunctor C 0).obj Y) (n : ℤ)) :
    originalProjectiveClass P I n (CohomologyClass.postcompMap I.ι' x) = x := by
  apply (CohomologyClass.postcompMap_bijective_of_isKProjective
    (F := P.cochainComplex) (n : ℤ) I.ι').injective
  exact originalProjectiveClass_augmentation P I n _

private theorem originalProjectiveClass_zero :
    originalProjectiveClass P I n 0 = 0 := by
  apply (CohomologyClass.postcompMap_bijective_of_isKProjective
    (F := P.cochainComplex) (n : ℤ) I.ι').injective
  rw [originalProjectiveClass_augmentation, map_zero]

private theorem originalProjectiveClass_add
    (z z' : CohomologyClass P.cochainComplex I.cochainComplex (n : ℤ)) :
    originalProjectiveClass P I n (z + z') =
      originalProjectiveClass P I n z + originalProjectiveClass P I n z' := by
  apply (CohomologyClass.postcompMap_bijective_of_isKProjective
    (F := P.cochainComplex) (n : ℤ) I.ι').injective
  rw [originalProjectiveClass_augmentation, map_add,
    originalProjectiveClass_augmentation, originalProjectiveClass_augmentation]

/-- The original additive Ext reader of a class in the actual supplied mixed complex. -/
def mixedExtClass :
    CohomologyClass P.cochainComplex I.cochainComplex (n : ℤ) →+ Ext.{w} X Y n where
  toFun z := P.extEquivCohomologyClass.symm
    (Classical.choose ((CohomologyClass.postcompMap_bijective_of_isKProjective
      (F := P.cochainComplex) (n : ℤ) I.ι').surjective z))
  map_zero' := by
    change P.extEquivCohomologyClass.symm (originalProjectiveClass P I n 0) = 0
    rw [originalProjectiveClass_zero, extEquivCohomologyClass_symm_zero]
  map_add' z z' := by
    change P.extEquivCohomologyClass.symm (originalProjectiveClass P I n (z + z')) =
      P.extEquivCohomologyClass.symm (originalProjectiveClass P I n z) +
        P.extEquivCohomologyClass.symm (originalProjectiveClass P I n z')
    rw [originalProjectiveClass_add, extEquivCohomologyClass_symm_add]

/-- The actual injective augmentation retains the original native projective Ext reader. -/
theorem mixedExtClass_projective_augmentation
    (x : CohomologyClass P.cochainComplex ((singleFunctor C 0).obj Y) (n : ℤ)) :
    mixedExtClass P I n (CohomologyClass.postcompMap I.ι' x) =
      P.extEquivCohomologyClass.symm x := by
  change P.extEquivCohomologyClass.symm
    (originalProjectiveClass P I n (CohomologyClass.postcompMap I.ι' x)) = _
  rw [originalProjectiveClass_postcomp]

/-- The actual projective augmentation retains the original native injective Ext reader. -/
theorem mixedExtClass_injective_augmentation
    (y : CohomologyClass ((singleFunctor C 0).obj X) I.cochainComplex (n : ℤ)) :
    mixedExtClass P I n (CohomologyClass.precompMap P.π' y) =
      I.extEquivCohomologyClass.symm y := by
  exact ext_read_eq_injective_of_augmentation_square P I n
    (originalProjectiveClass P I n (CohomologyClass.precompMap P.π' y)) y
    (originalProjectiveClass_augmentation P I n _)

/-- The original projective forward reader reconstructs the given mixed class. -/
theorem mixedExtClass_projective_read
    (z : CohomologyClass P.cochainComplex I.cochainComplex (n : ℤ)) :
    CohomologyClass.postcompMap I.ι' (P.extEquivCohomologyClass (mixedExtClass P I n z)) = z := by
  change CohomologyClass.postcompMap I.ι'
    (P.extEquivCohomologyClass (P.extEquivCohomologyClass.symm
      (originalProjectiveClass P I n z))) = z
  rw [Equiv.apply_symm_apply]
  exact originalProjectiveClass_augmentation P I n z

/-- Original mixed classes are distinguished by their native Ext reader. -/
theorem mixedExtClass_injective : Function.Injective (mixedExtClass P I n) := by
  intro z z' h
  have h' := congrArg (fun e => CohomologyClass.postcompMap I.ι'
    (P.extEquivCohomologyClass e)) h
  simpa only [mixedExtClass_projective_read] using h'

/-- Every original Ext class has an actual supplied mixed-resolution representative. -/
theorem mixedExtClass_surjective : Function.Surjective (mixedExtClass P I n) := by
  intro e
  refine ⟨CohomologyClass.postcompMap I.ι' (P.extEquivCohomologyClass e), ?_⟩
  rw [mixedExtClass_projective_augmentation, Equiv.symm_apply_apply]

/-- The actual mixed Ext reader is bijective, using the provided models. -/
theorem mixedExtClass_bijective : Function.Bijective (mixedExtClass P I n) :=
  ⟨mixedExtClass_injective P I n, mixedExtClass_surjective P I n⟩

/-- The original injective forward reader reconstructs the same given mixed class. -/
theorem mixedExtClass_injective_read
    (z : CohomologyClass P.cochainComplex I.cochainComplex (n : ℤ)) :
    CohomologyClass.precompMap P.π' (I.extEquivCohomologyClass (mixedExtClass P I n z)) = z := by
  apply mixedExtClass_injective P I n
  rw [mixedExtClass_injective_augmentation, Equiv.symm_apply_apply]

/-- Zero native Ext reader is exactly zero original mixed cohomology class. -/
theorem mixedExtClass_eq_zero_iff
    (z : CohomologyClass P.cochainComplex I.cochainComplex (n : ℤ)) :
    mixedExtClass P I n z = 0 ↔ z = 0 := by
  constructor
  · intro h
    apply mixedExtClass_injective P I n
    simpa only [map_zero] using h
  · rintro rfl
    exact map_zero _

section Derived

variable [HasDerivedCategory.{t} C]

/-- The given mixed class has its actual native two-augmentation derived roof. -/
theorem mixedExtClass_hom
    (z : CohomologyClass P.cochainComplex I.cochainComplex (n : ℤ)) :
    (mixedExtClass P I n z).hom =
      inv (DerivedCategory.Q.map P.π') ≫ z.toShiftedHom ≫
        (inv (DerivedCategory.Q.map I.ι'))⟦(n : ℤ)⟧' := by
  change (P.extEquivCohomologyClass.symm (originalProjectiveClass P I n z)).hom = _
  rw [extEquivCohomologyClass_symm_hom]
  have hs := congrArg CohomologyClass.toShiftedHom
    (originalProjectiveClass_augmentation P I n z)
  rw [CohomologyClass.toShiftedHom_postcompMap] at hs
  rw [← hs]
  simp only [Category.assoc, ← Functor.map_comp, IsIso.hom_inv_id,
    Functor.map_id, Category.comp_id]

end Derived

end CategoryTheory.ProjectiveResolution
