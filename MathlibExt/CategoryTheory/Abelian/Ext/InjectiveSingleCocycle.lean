/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Algebra.Homology.HomComplex.CohomologyCompositionNaturality
public import Mathlib.CategoryTheory.Abelian.Injective.Ext

/-!
# All-degree native ExtMk readers for specified injective resolutions

An actual native single-source cocycle has an original injective degree
component. Reading this arrow and applying the existing injective ExtMk
constructor gives exactly the native inverse cohomology equivalence.

Only the specified injective resolution and the native HasExt condition
are required. No global enough-injectives hypothesis or new cohomology,
Ext or resolution equivalence is introduced. Category, Ext and derived
category universes remain independent.
-/

@[expose] public noncomputable section

set_option autoImplicit false

open CategoryTheory CategoryTheory.Abelian CategoryTheory.Limits
open CochainComplex CochainComplex.HomComplex

namespace CategoryTheory.InjectiveResolution

universe u v w t

variable {C : Type u} [Category.{v} C] [Abelian C]
  {X Y : C} (I : InjectiveResolution Y) (n : ℕ)

/-- The original injective degree arrow of an actual native single-source cocycle. -/
def singleCocycleArrow (z : Cocycle ((singleFunctor C 0).obj X) I.cochainComplex (n : ℤ)) :
    X ⟶ I.cocomplex.X n :=
  (HomologicalComplex.singleObjXSelf (.up ℤ) 0 X).inv ≫ z.1.v 0 (n : ℤ) (by simp) ≫
    (I.cochainComplexXIso (n : ℤ) n rfl).hom

/-- The actual native single constructor retains its original injective degree arrow. -/
theorem singleCocycleArrow_fromSingleMk (f : X ⟶ I.cochainComplex.X (n : ℤ))
    (hf : f ≫ I.cochainComplex.d (n : ℤ) ((n + 1 : ℕ) : ℤ) = 0) :
    singleCocycleArrow I n (Cocycle.fromSingleMk f (by simp)
      ((n + 1 : ℕ) : ℤ) (by lia) hf) = f ≫ (I.cochainComplexXIso (n : ℤ) n rfl).hom := by
  change (HomologicalComplex.singleObjXSelf (.up ℤ) 0 X).inv ≫
      (Cochain.fromSingleMk f (by simp)).v 0 (n : ℤ) (by simp) ≫
        (I.cochainComplexXIso (n : ℤ) n rfl).hom = _
  rw [Cochain.fromSingleMk_v]
  simp only [Category.assoc, Iso.inv_hom_id_assoc]

/-- Every actual original injective arrow read from a single-source cocycle is closed. -/
theorem singleCocycleArrow_closed
    (z : Cocycle ((singleFunctor C 0).obj X) I.cochainComplex (n : ℤ)) :
    singleCocycleArrow I n z ≫ I.cocomplex.d n (n + 1) = 0 := by
  obtain ⟨f, hf, rfl⟩ := Cocycle.fromSingleMk_surjective z (n : ℤ) (by simp)
    ((n + 1 : ℕ) : ℤ) (by lia)
  rw [singleCocycleArrow_fromSingleMk,
    ← cancel_mono (I.cochainComplexXIso ((n + 1 : ℕ) : ℤ) (n + 1) rfl).inv]
  simpa only [I.cochainComplex_d _ _ n (n + 1) rfl rfl,
    Category.assoc, CategoryTheory.Limits.zero_comp] using hf

@[simp]
theorem singleCocycleArrow_zero :
    singleCocycleArrow I n (0 : Cocycle ((singleFunctor C 0).obj X) I.cochainComplex (n : ℤ)) =
      0 := by
  simp only [singleCocycleArrow, Cocycle.coe_zero, Cochain.zero_v,
    CategoryTheory.Limits.comp_zero, CategoryTheory.Limits.zero_comp]

/-- The actual injective arrow reader preserves original cocycle addition. -/
theorem singleCocycleArrow_add
    (z z' : Cocycle ((singleFunctor C 0).obj X) I.cochainComplex (n : ℤ)) :
    singleCocycleArrow I n (z + z') = singleCocycleArrow I n z + singleCocycleArrow I n z' := by
  simp only [singleCocycleArrow, Cocycle.coe_add, Cochain.add_v,
    Preadditive.comp_add, Preadditive.add_comp]

/-- The original injective arrow reader as an actual additive map. -/
def singleCocycleArrowAddHom :
    Cocycle ((singleFunctor C 0).obj X) I.cochainComplex (n : ℤ) →+ (X ⟶ I.cocomplex.X n) where
  toFun := singleCocycleArrow I n
  map_zero' := singleCocycleArrow_zero I n
  map_add' := singleCocycleArrow_add I n

@[simp]
theorem singleCocycleArrow_neg
    (z : Cocycle ((singleFunctor C 0).obj X) I.cochainComplex (n : ℤ)) :
    singleCocycleArrow I n (-z) = -singleCocycleArrow I n z :=
  (singleCocycleArrowAddHom I n).map_neg z

section Ext

variable [HasExt.{w} C]

/-- Native injective ExtMk of the original arrow gives exactly the actual single-source class. -/
theorem extEquivCohomologyClass_extMk_singleCocycle
    (z : Cocycle ((singleFunctor C 0).obj X) I.cochainComplex (n : ℤ)) :
    I.extEquivCohomologyClass
        (I.extMk (singleCocycleArrow I n z) (n + 1) rfl (singleCocycleArrow_closed I n z)) =
      CohomologyClass.mk z := by
  obtain ⟨f, hf, rfl⟩ := Cocycle.fromSingleMk_surjective z (n : ℤ) (by simp)
    ((n + 1 : ℕ) : ℤ) (by lia)
  rw [extEquivCohomologyClass_extMk]
  simp only [singleCocycleArrow_fromSingleMk, Category.assoc, Iso.hom_inv_id, Category.comp_id]

/-- The existing inverse injective cohomology equivalence is exactly ExtMk of the actual arrow. -/
theorem extMk_singleCocycle_eq
    (z : Cocycle ((singleFunctor C 0).obj X) I.cochainComplex (n : ℤ)) :
    I.extMk (singleCocycleArrow I n z) (n + 1) rfl (singleCocycleArrow_closed I n z) =
      I.extEquivCohomologyClass.symm (CohomologyClass.mk z) := by
  apply I.extEquivCohomologyClass.injective
  rw [Equiv.apply_symm_apply]
  exact extEquivCohomologyClass_extMk_singleCocycle I n z

/-- Native injective ExtMk of the read arrow vanishes exactly for an original coboundary class. -/
theorem extMk_singleCocycle_eq_zero_iff
    (z : Cocycle ((singleFunctor C 0).obj X) I.cochainComplex (n : ℤ)) :
    I.extMk (singleCocycleArrow I n z) (n + 1) rfl (singleCocycleArrow_closed I n z) = 0 ↔
      z ∈ coboundaries ((singleFunctor C 0).obj X) I.cochainComplex (n : ℤ) := by
  rw [← I.extEquivCohomologyClass.apply_eq_iff_eq,
    extEquivCohomologyClass_extMk_singleCocycle, extEquivCohomologyClass_zero,
    CohomologyClass.mk_eq_zero_iff]

end Ext

section Derived

variable [HasExt.{w} C] [HasDerivedCategory.{t} C]

/-- The actual inverse injective equivalence has the native terminal-augmentation roof. -/
theorem extEquivCohomologyClass_symm_hom
    (x : CohomologyClass ((singleFunctor C 0).obj X) I.cochainComplex (n : ℤ)) :
    (I.extEquivCohomologyClass.symm x).hom =
      x.toShiftedHom ≫ (inv (DerivedCategory.Q.map I.ι'))⟦(n : ℤ)⟧' := by
  obtain ⟨z, rfl⟩ := x.mk_surjective
  simp only [extEquivCohomologyClass_symm_mk_hom,
    DerivedCategory.singleFunctorIsoCompQ, Iso.refl_hom, Iso.refl_inv, NatTrans.id_app,
    ShiftedHom.mk₀_id_comp, ShiftedHom.comp_mk₀, Functor.map_comp, Functor.map_id,
    Category.comp_id,
    CohomologyClass.toShiftedHom_mk]
  have hid : (𝟙 ((DerivedCategory.singleFunctor C 0).obj Y))⟦(n : ℤ)⟧' =
      𝟙 (((DerivedCategory.singleFunctor C 0).obj Y)⟦(n : ℤ)⟧) :=
    (shiftFunctor (DerivedCategory C) (n : ℤ)).map_id _
  rw [hid]
  have hcomp :
      (inv (DerivedCategory.Q.map I.ι'))⟦(n : ℤ)⟧' ≫
        𝟙 (((DerivedCategory.singleFunctor C 0).obj Y)⟦(n : ℤ)⟧) =
          (inv (DerivedCategory.Q.map I.ι'))⟦(n : ℤ)⟧' :=
    Category.comp_id ((inv (DerivedCategory.Q.map I.ι'))⟦(n : ℤ)⟧')
  exact congrArg
    (fun a => ShiftedHom.map (Cocycle.equivHomShift.symm z) DerivedCategory.Q ≫ a) hcomp

/-- Every actual injective class retains the original terminal-augmentation reader. -/
theorem extEquivCohomologyClass_symm_after_augmentation
    (x : CohomologyClass ((singleFunctor C 0).obj X) I.cochainComplex (n : ℤ)) :
    (I.extEquivCohomologyClass.symm x).hom ≫ (DerivedCategory.Q.map I.ι')⟦(n : ℤ)⟧' =
      x.toShiftedHom := by
  rw [extEquivCohomologyClass_symm_hom, Category.assoc, ← Functor.map_comp,
    IsIso.inv_hom_id, Functor.map_id, Category.comp_id]

/-- The native forward injective equivalence has the same actual augmentation computation. -/
theorem extEquivCohomologyClass_toShiftedHom (e : Ext.{w} X Y n) :
    (I.extEquivCohomologyClass e).toShiftedHom =
      e.hom ≫ (DerivedCategory.Q.map I.ι')⟦(n : ℤ)⟧' := by
  simpa only [Equiv.symm_apply_apply] using
    (extEquivCohomologyClass_symm_after_augmentation I n (I.extEquivCohomologyClass e)).symm

end Derived

end CategoryTheory.InjectiveResolution
