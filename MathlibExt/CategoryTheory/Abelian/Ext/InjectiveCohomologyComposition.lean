/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.CategoryTheory.Abelian.Ext.InjectiveCohomologyNaturality
public import MathlibExt.CategoryTheory.Abelian.Ext.ShiftedHomTerminalCancellation

/-!
# Native Ext products from supplied injective cochain models

The original source augmentation reads a morphism class between two
supplied injective models through the existing native Ext equivalence.
Composing an actual single-source class with such a model class gives
the native Yoneda product. The intermediate injective augmentation
cancels and the terminal inverse augmentation remains.

Native cocycle composition supplies its original degree components and
shift convention. The category needs only Abelian C, explicit HasExt
and the provided models; the derived reader keeps its own universe.
-/

@[expose] public noncomputable section

set_option autoImplicit false

open CategoryTheory CategoryTheory.Abelian CategoryTheory.Limits
open CochainComplex CochainComplex.HomComplex

namespace CategoryTheory.InjectiveResolution

universe u v w t

variable {C : Type u} [Category.{v} C] [Abelian C] [HasExt.{w} C]
  {W X Y Z : C} (I : InjectiveResolution X) (J : InjectiveResolution Y)
  (K : InjectiveResolution Z)

/-- The actual source augmentation reads a supplied injective-model cohomology class. -/
def modelExtClass (n : ℕ)
    (x : CohomologyClass I.cochainComplex J.cochainComplex (n : ℤ)) : Ext X Y n :=
  J.extEquivCohomologyClass.symm (CohomologyClass.precompMap I.ι' x)

/-- An original model cocycle gives ExtMk of its actual source-augmentation degree arrow. -/
theorem modelExtClass_mk (n : ℕ) (x : Cocycle I.cochainComplex J.cochainComplex (n : ℤ)) :
    modelExtClass I J n (CohomologyClass.mk x) =
      J.extMk (singleCocycleArrow J n (x.precomp I.ι')) (n + 1) rfl
        (singleCocycleArrow_closed J n _) :=
  (extMk_singleCocycle_eq J n (x.precomp I.ι')).symm

section Derived

variable [HasDerivedCategory.{t} C]

/-- The native injective-model Ext reader has the original two-augmentation roof. -/
theorem modelExtClass_hom (n : ℕ)
    (x : CohomologyClass I.cochainComplex J.cochainComplex (n : ℤ)) :
    (modelExtClass I J n x).hom =
      DerivedCategory.Q.map I.ι' ≫ x.toShiftedHom ≫
        (inv (DerivedCategory.Q.map J.ι'))⟦(n : ℤ)⟧' := by
  simp only [modelExtClass, extEquivCohomologyClass_symm_hom,
    CohomologyClass.toShiftedHom_precompMap, Category.assoc]

end Derived

/-- The actual middle injective augmentation cancels in the native Yoneda product. -/
theorem single_comp_modelExtClass (n m p : ℕ) (h : n + m = p)
    (x : CohomologyClass ((singleFunctor C 0).obj W) I.cochainComplex (n : ℤ))
    (y : CohomologyClass I.cochainComplex J.cochainComplex (m : ℤ)) :
    (I.extEquivCohomologyClass.symm x).comp (modelExtClass I J m y) h =
      J.extEquivCohomologyClass.symm (CohomologyClass.comp x y (by exact_mod_cast h)) := by
  letI := HasDerivedCategory.standard C
  apply Ext.homEquiv.injective
  simp only [Ext.comp_hom, modelExtClass_hom, extEquivCohomologyClass_symm_hom,
    CohomologyClass.toShiftedHom_comp]
  exact ShiftedHom.comp_cancel_middle_terminal (DerivedCategory.Q.map I.ι')
    (inv (DerivedCategory.Q.map J.ι')) x.toShiftedHom y.toShiftedHom
      (by exact_mod_cast (Nat.add_comm m n).trans h)

/-- Actual classes between three provided injective models compose by native cohomology. -/
theorem modelExtClass_comp (n m p : ℕ) (h : n + m = p)
    (x : CohomologyClass I.cochainComplex J.cochainComplex (n : ℤ))
    (y : CohomologyClass J.cochainComplex K.cochainComplex (m : ℤ)) :
    (modelExtClass I J n x).comp (modelExtClass J K m y) h =
      modelExtClass I K p (CohomologyClass.comp x y (by exact_mod_cast h)) := by
  have hc := single_comp_modelExtClass J K n m p h
    (CohomologyClass.precompMap I.ι' x) y
  simpa only [modelExtClass, CohomologyClass.precompMap_compClass] using hc

/-- Native ExtMk of the actual injective degree arrows retains the original cocycle product. -/
theorem extMk_singleCocycle_comp (n m p : ℕ) (h : n + m = p)
    (x : Cocycle ((singleFunctor C 0).obj W) I.cochainComplex (n : ℤ))
    (y : Cocycle I.cochainComplex J.cochainComplex (m : ℤ)) :
    (I.extMk (singleCocycleArrow I n x) (n + 1) rfl (singleCocycleArrow_closed I n x)).comp
      (J.extMk (singleCocycleArrow J m (y.precomp I.ι')) (m + 1) rfl
        (singleCocycleArrow_closed J m _)) h =
      J.extMk (singleCocycleArrow J p (x.comp y (by exact_mod_cast h))) (p + 1) rfl
        (singleCocycleArrow_closed J p _) := by
  simpa only [modelExtClass, CohomologyClass.precompMap_mk, extMk_singleCocycle_eq,
    CohomologyClass.comp_mk] using
      single_comp_modelExtClass I J n m p h (CohomologyClass.mk x) (CohomologyClass.mk y)

end CategoryTheory.InjectiveResolution
