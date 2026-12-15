/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.CategoryTheory.Abelian.Ext.ResolutionCocycleReaders
public import MathlibExt.CategoryTheory.Abelian.Ext.ShiftedHomCancellation

/-!
# Actual projective-resolution cohomology composition and Ext products

A class of morphisms between two specified projective cochain models
gives an Ext class through the existing coefficient augmentation and
native projective cohomology equivalence. Composing it with an arbitrary
native single-coefficient class gives the Yoneda product.

The actual intermediate projective augmentation cancels by the native
shifted-composition identity. Thus the product is the original cocycle
composition, including all its degree components; no guessed degree-only
scalar is inserted. Arbitrary source, target, Ext and derived-category
universes and supplied projective models are retained.
-/

@[expose] public noncomputable section

set_option autoImplicit false

open CategoryTheory CategoryTheory.Abelian CategoryTheory.Limits
open CochainComplex CochainComplex.HomComplex

namespace CategoryTheory.ProjectiveResolution

universe u v w t

variable {C : Type u} [Category.{v} C] [Abelian C] [HasExt.{w} C]
  {X Y Z : C} (P : ProjectiveResolution X) (Q : ProjectiveResolution Y)
  (T : ProjectiveResolution Z)

/-- The original coefficient augmentation and native Ext equivalence read a supplied-model class. -/
def modelExtClass (n : ℕ)
    (x : CohomologyClass P.cochainComplex Q.cochainComplex (n : ℤ)) : Ext X Y n :=
  P.extEquivCohomologyClass.symm (CohomologyClass.postcompMap Q.π' x)

/-- An actual cocycle gives the native ExtMk of its original augmentation-valued component. -/
theorem modelExtClass_mk (n : ℕ) (x : Cocycle P.cochainComplex Q.cochainComplex (n : ℤ)) :
    modelExtClass P Q n (CohomologyClass.mk x) =
      P.extMk (singleCocycleArrow P n (x.postcomp Q.π')) (n + 1) rfl
        (singleCocycleArrow_closed P n _) :=
  (extMk_singleCocycle_eq P n (x.postcomp Q.π')).symm

section Derived

variable [HasDerivedCategory.{t} C]

/-- The supplied-model Ext class has its actual native two-augmentation roof. -/
theorem modelExtClass_hom (n : ℕ)
    (x : CohomologyClass P.cochainComplex Q.cochainComplex (n : ℤ)) :
    (modelExtClass P Q n x).hom =
      inv (DerivedCategory.Q.map P.π') ≫ x.toShiftedHom ≫
        (DerivedCategory.Q.map Q.π')⟦(n : ℤ)⟧' := by
  simp only [modelExtClass, extEquivCohomologyClass_symm_hom,
    CohomologyClass.toShiftedHom_postcompMap]

/-- The actual intermediate projective model cancels, giving the original cohomology product. -/
theorem modelExtClass_comp_single (n m p : ℕ) (h : n + m = p)
    (x : CohomologyClass P.cochainComplex Q.cochainComplex (n : ℤ))
    (y : CohomologyClass Q.cochainComplex ((singleFunctor C 0).obj Z) (m : ℤ)) :
    (modelExtClass P Q n x).comp (Q.extEquivCohomologyClass.symm y) h =
      P.extEquivCohomologyClass.symm (CohomologyClass.comp x y (by exact_mod_cast h)) := by
  apply Ext.homEquiv.injective
  simp only [Ext.comp_hom, modelExtClass_hom, extEquivCohomologyClass_symm_hom,
    CohomologyClass.toShiftedHom_comp]
  exact ShiftedHom.comp_cancel_middle (inv (DerivedCategory.Q.map P.π'))
    (DerivedCategory.Q.map Q.π') x.toShiftedHom y.toShiftedHom
      (by exact_mod_cast (Nat.add_comm m n).trans h)

/-- Two actual supplied-model classes compose by the native two-variable cohomology operation. -/
theorem modelExtClass_comp (n m p : ℕ) (h : n + m = p)
    (x : CohomologyClass P.cochainComplex Q.cochainComplex (n : ℤ))
    (y : CohomologyClass Q.cochainComplex T.cochainComplex (m : ℤ)) :
    (modelExtClass P Q n x).comp (modelExtClass Q T m y) h =
      modelExtClass P T p (CohomologyClass.comp x y (by exact_mod_cast h)) := by
  have hc := modelExtClass_comp_single P Q n m p h x (CohomologyClass.postcompMap T.π' y)
  simpa only [modelExtClass, CohomologyClass.postcompMap_compClass] using hc

/-- Native ExtMk of arbitrary single-cocycle arrows composes through an actual model lift. -/
theorem extMk_singleCocycle_comp (n m p : ℕ) (h : n + m = p)
    (x : Cocycle P.cochainComplex Q.cochainComplex (n : ℤ))
    (y : Cocycle Q.cochainComplex ((singleFunctor C 0).obj Z) (m : ℤ)) :
    (P.extMk (singleCocycleArrow P n (x.postcomp Q.π')) (n + 1) rfl
        (singleCocycleArrow_closed P n _)).comp
      (Q.extMk (singleCocycleArrow Q m y) (m + 1) rfl (singleCocycleArrow_closed Q m y)) h =
    P.extMk (singleCocycleArrow P p (x.comp y (by exact_mod_cast h))) (p + 1) rfl
      (singleCocycleArrow_closed P p _) := by
  simpa only [modelExtClass, CohomologyClass.postcompMap_mk,
    extMk_singleCocycle_eq, CohomologyClass.comp_mk] using
      modelExtClass_comp_single P Q n m p h (CohomologyClass.mk x) (CohomologyClass.mk y)

end Derived

end CategoryTheory.ProjectiveResolution
