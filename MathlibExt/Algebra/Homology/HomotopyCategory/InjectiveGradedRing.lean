/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Algebra.Homology.HomotopyCategory.HomComplexGradedRing
public import MathlibExt.Algebra.Homology.HomotopyCategory.HomComplexKInjectiveProduct
public import Mathlib.Algebra.Homology.HomotopyCategory.HomComplexSingle
public import Mathlib.CategoryTheory.Abelian.Injective.Extend

/-!
# Negative grades for supplied injective resolutions

Native extension by zero gives each supplied injective resolution a complex that is
strictly supported in nonnegative cochain degrees. Its negative-degree cochains from
the actual singleton source vanish. K-injective locality then proves that negative
self cohomology classes vanish, without an Ext-size hypothesis or an assumed output
vanishing law.
-/

@[expose] public section

noncomputable section

universe u v

open CategoryTheory CochainComplex HomComplex

namespace CategoryTheory.InjectiveResolution

variable {C : Type u} [Category.{v} C] [Abelian C] {X : C}

/-- A negative-degree cocycle from the actual singleton source into a supplied
injective resolution is zero. The target term is zero by native extension support. -/
theorem cocycleFromSingle_eq_zero_of_neg (I : InjectiveResolution X) {n : ℤ}
    (hn : n < 0)
    (x : Cocycle ((CochainComplex.singleFunctor C 0).obj X) I.cochainComplex n) : x = 0 := by
  apply Cocycle.ext
  apply (Cochain.fromSingleEquiv (X := X) (K := I.cochainComplex) (zero_add n)).injective
  exact (CochainComplex.isZero_of_isStrictlyGE I.cochainComplex 0 n hn).eq_of_tgt _ _

/-- Negative-degree classes with the actual singleton source vanish in a supplied
injective resolution, using the native zero target term. -/
theorem cohomologyClassFromSingle_eq_zero_of_neg (I : InjectiveResolution X) {n : ℤ}
    (hn : n < 0)
    (σ : CohomologyClass ((CochainComplex.singleFunctor C 0).obj X) I.cochainComplex n) :
    σ = 0 := by
  obtain ⟨x, rfl⟩ := CohomologyClass.mk_surjective σ
  simp only [I.cocycleFromSingle_eq_zero_of_neg hn x, CohomologyClass.mk_zero]

/-- Negative self cohomology classes of a supplied injective resolution vanish.
Actual augmentation precomposition is injective by native K-injective locality;
its source class is zero by extension support. -/
theorem endCohomologyClass_eq_zero_of_neg (I : InjectiveResolution X) {n : ℤ}
    (hn : n < 0) (σ : CohomologyClass I.cochainComplex I.cochainComplex n) : σ = 0 := by
  apply (CohomologyClass.precomp_bijective_of_quasiIso
    (L := I.cochainComplex) I.ι' n).injective
  simpa only [map_zero] using
    I.cohomologyClassFromSingle_eq_zero_of_neg hn (CohomologyClass.precomp I.ι' σ)

end CategoryTheory.InjectiveResolution
