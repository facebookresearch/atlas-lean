/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.CategoryTheory.Abelian.Ext.MixedResolutionClass
public import MathlibExt.Algebra.Homology.HomComplex.CohomologyHomotopyMaps
public import MathlibExt.CategoryTheory.Abelian.Ext.InjectiveCohomologyNaturality
public import MathlibExt.CategoryTheory.Abelian.Ext.ResolutionCocycleReaders

/-!
# Mixed Ext naturality for original augmentation homotopies

An integer-indexed comparison map need only commute with its original
augmentation up to a specified native homotopy. The native zero-class
homotopy identity and the actual mixed augmentation charts then give
the same intrinsic source or coefficient Ext map.

No output equality, isomorphism or global enough-object condition is
assumed. The original chain map and augmentation homotopy remain the
data, with the supplied projective/injective models and explicit HasExt.
-/

@[expose] public noncomputable section

set_option autoImplicit false

open CategoryTheory CategoryTheory.Abelian
open CochainComplex CochainComplex.HomComplex

namespace CategoryTheory.ProjectiveResolution

universe u v w

variable {C : Type u} [Category.{v} C] [Abelian C] [HasExt.{w} C]
  {X X' Y Y' : C} (P : ProjectiveResolution X) (I : InjectiveResolution Y) (n : ℕ)

/-- A native source augmentation homotopy retains the intrinsic Ext pullback. -/
theorem mixedExtClass_precomp_of_homotopy (P' : ProjectiveResolution X') (f : X' ⟶ X)
    (φ : P'.cochainComplex ⟶ P.cochainComplex)
    (hφ : Homotopy (φ ≫ P.π') (P'.π' ≫ (singleFunctor C 0).map f))
    (z : CohomologyClass P.cochainComplex I.cochainComplex (n : ℤ)) :
    mixedExtClass P' I n (CohomologyClass.precompMap φ z) =
      (Ext.mk₀ f).comp (mixedExtClass P I n z) (zero_add n) := by
  let y := I.extEquivCohomologyClass (mixedExtClass P I n z)
  have hz : CohomologyClass.precompMap P.π' y = z :=
    mixedExtClass_injective_read P I n z
  have hc := congrArg (fun t :
      CohomologyClass ((singleFunctor C 0).obj X) I.cochainComplex (n : ℤ) →+
        CohomologyClass P'.cochainComplex I.cochainComplex (n : ℤ) => t y)
    (CohomologyClass.precompMap_comp φ P.π')
  have hd := congrArg (fun t :
      CohomologyClass ((singleFunctor C 0).obj X) I.cochainComplex (n : ℤ) →+
        CohomologyClass P'.cochainComplex I.cochainComplex (n : ℤ) => t y)
    (CohomologyClass.precompMap_comp P'.π' ((singleFunctor C 0).map f))
  simp only [AddMonoidHom.comp_apply] at hc hd
  rw [← hz, hc, CohomologyClass.precompMap_eq_of_homotopy hφ y, ← hd,
    mixedExtClass_injective_augmentation, mixedExtClass_injective_augmentation]
  exact InjectiveResolution.extEquivCohomologyClass_symm_precomp I f y

/-- A native coefficient augmentation homotopy retains the intrinsic Ext transformation. -/
theorem mixedExtClass_postcomp_of_homotopy (J : InjectiveResolution Y') (g : Y ⟶ Y')
    (ψ : I.cochainComplex ⟶ J.cochainComplex)
    (hψ : Homotopy (I.ι' ≫ ψ) ((singleFunctor C 0).map g ≫ J.ι'))
    (z : CohomologyClass P.cochainComplex I.cochainComplex (n : ℤ)) :
    mixedExtClass P J n (CohomologyClass.postcompMap ψ z) =
      (mixedExtClass P I n z).comp (Ext.mk₀ g) (add_zero n) := by
  let x := P.extEquivCohomologyClass (mixedExtClass P I n z)
  have hz : CohomologyClass.postcompMap I.ι' x = z :=
    mixedExtClass_projective_read P I n z
  have hc := congrArg (fun t :
      CohomologyClass P.cochainComplex ((singleFunctor C 0).obj Y) (n : ℤ) →+
        CohomologyClass P.cochainComplex J.cochainComplex (n : ℤ) => t x)
    (CohomologyClass.postcompMap_comp I.ι' ψ)
  have hd := congrArg (fun t :
      CohomologyClass P.cochainComplex ((singleFunctor C 0).obj Y) (n : ℤ) →+
        CohomologyClass P.cochainComplex J.cochainComplex (n : ℤ) => t x)
    (CohomologyClass.postcompMap_comp ((singleFunctor C 0).map g) J.ι')
  simp only [AddMonoidHom.comp_apply] at hc hd
  rw [← hz, hc, CohomologyClass.postcompMap_eq_of_homotopy hψ x, ← hd,
    mixedExtClass_projective_augmentation, mixedExtClass_projective_augmentation]
  exact extEquivCohomologyClass_symm_postcomp P n g x

end CategoryTheory.ProjectiveResolution
