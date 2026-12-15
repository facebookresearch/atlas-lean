/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.CategoryTheory.Abelian.Ext.MixedResolutionHomotopyNaturality

/-!
# Actual chain-map naturality of supplied mixed Ext readers

An arbitrary integer-indexed map between the supplied projective complexes
acts contravariantly when its original augmentation square commutes.
An arbitrary map between supplied injective complexes acts covariantly
when its original augmentation square commutes. Both maps retain the
intrinsic Ext arrows of the given mixed cohomology class.

The maps need not arise from a chosen resolution factory or from a
natural-number-indexed lift. The original augmentation equations and
existing single-model readers prove the laws for every degree, with only
Abelian C, explicit HasExt and the provided models.
-/

@[expose] public noncomputable section

set_option autoImplicit false

open CategoryTheory CategoryTheory.Abelian
open CochainComplex CochainComplex.HomComplex

namespace CategoryTheory.ProjectiveResolution

universe u v w

variable {C : Type u} [Category.{v} C] [Abelian C] [HasExt.{w} C]
  {X X' Y Y' : C} (P : ProjectiveResolution X) (I : InjectiveResolution Y) (n : ℕ)

/-- Every actual compatible projective chain map gives the intrinsic source pullback. -/
theorem mixedExtClass_precomp (P' : ProjectiveResolution X') (f : X' ⟶ X)
    (φ : P'.cochainComplex ⟶ P.cochainComplex)
    (hφ : φ ≫ P.π' = P'.π' ≫ (singleFunctor C 0).map f)
    (z : CohomologyClass P.cochainComplex I.cochainComplex (n : ℤ)) :
    mixedExtClass P' I n (CohomologyClass.precompMap φ z) =
      (Ext.mk₀ f).comp (mixedExtClass P I n z) (zero_add n) :=
  mixedExtClass_precomp_of_homotopy P I n P' f φ (Homotopy.ofEq hφ) z

/-- Every actual compatible injective chain map gives the intrinsic coefficient transformation. -/
theorem mixedExtClass_postcomp (J : InjectiveResolution Y') (g : Y ⟶ Y')
    (ψ : I.cochainComplex ⟶ J.cochainComplex)
    (hψ : I.ι' ≫ ψ = (singleFunctor C 0).map g ≫ J.ι')
    (z : CohomologyClass P.cochainComplex I.cochainComplex (n : ℤ)) :
    mixedExtClass P J n (CohomologyClass.postcompMap ψ z) =
      (mixedExtClass P I n z).comp (Ext.mk₀ g) (add_zero n) :=
  mixedExtClass_postcomp_of_homotopy P I n J g ψ (Homotopy.ofEq hψ) z

/-- Actual compatible chain maps in both supplied models retain the original two Ext arrows. -/
theorem mixedExtClass_precomp_postcomp (P' : ProjectiveResolution X')
    (J : InjectiveResolution Y') (f : X' ⟶ X) (g : Y ⟶ Y')
    (φ : P'.cochainComplex ⟶ P.cochainComplex)
    (hφ : φ ≫ P.π' = P'.π' ≫ (singleFunctor C 0).map f)
    (ψ : I.cochainComplex ⟶ J.cochainComplex)
    (hψ : I.ι' ≫ ψ = (singleFunctor C 0).map g ≫ J.ι')
    (z : CohomologyClass P.cochainComplex I.cochainComplex (n : ℤ)) :
    mixedExtClass P' J n
      (CohomologyClass.postcompMap ψ (CohomologyClass.precompMap φ z)) =
        ((Ext.mk₀ f).comp (mixedExtClass P I n z) (zero_add n)).comp
          (Ext.mk₀ g) (add_zero n) := by
  rw [mixedExtClass_postcomp P' I n J g ψ hψ,
    mixedExtClass_precomp P I n P' f φ hφ]

end CategoryTheory.ProjectiveResolution
