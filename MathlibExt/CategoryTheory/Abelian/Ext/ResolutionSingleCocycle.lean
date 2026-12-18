/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Algebra.Homology.HomComplex.CohomologyCompositionShift
public import Mathlib.CategoryTheory.Abelian.Projective.Ext

/-!
# Native Ext constructors from arbitrary specified single cocycles

A native cocycle from the cochain extension of a specified projective
resolution to a single coefficient complex has an original degree-`n`
arrow. Reading that arrow and applying the existing `extMk` constructor
gives exactly the native inverse projective cohomology equivalence.

The arrow is computed from the original degree component and the native
extension/single-complex isomorphisms. It is closed, additive and natural
in actual resolution lifts and coefficient maps. Degree zero and every
higher degree use the same native constructor, with no new equivalence.
-/

@[expose] public noncomputable section

set_option autoImplicit false

open CategoryTheory CategoryTheory.Abelian CategoryTheory.Limits
open CochainComplex CochainComplex.HomComplex

namespace CategoryTheory.ProjectiveResolution

universe u v w t

variable {C : Type u} [Category.{v} C] [Abelian C]
  {X Y : C} (P : ProjectiveResolution X) (n : ℕ)

/-- The original projective-resolution arrow read from an actual native single cocycle. -/
def singleCocycleArrow (z : Cocycle P.cochainComplex ((singleFunctor C 0).obj Y) (n : ℤ)) :
    P.complex.X n ⟶ Y :=
  (P.cochainComplexXIso (-(n : ℤ)) n rfl).inv ≫ z.1.v (-(n : ℤ)) 0 (by simp) ≫
    (HomologicalComplex.singleObjXSelf (.up ℤ) 0 Y).hom

/-- Reading a native single constructor recovers its original arrow through the native extension. -/
theorem singleCocycleArrow_toSingleMk (f : P.cochainComplex.X (-(n : ℤ)) ⟶ Y)
    (hf : P.cochainComplex.d (-((n + 1 : ℕ) : ℤ)) (-(n : ℤ)) ≫ f = 0) :
    singleCocycleArrow P n (Cocycle.toSingleMk f (by simp)
      (-((n + 1 : ℕ) : ℤ)) (by lia) hf) =
        (P.cochainComplexXIso (-(n : ℤ)) n rfl).inv ≫ f := by
  change (P.cochainComplexXIso (-(n : ℤ)) n rfl).inv ≫
      (Cochain.toSingleMk f (by simp)).v (-(n : ℤ)) 0 (by simp) ≫
        (HomologicalComplex.singleObjXSelf (.up ℤ) 0 Y).hom = _
  rw [Cochain.toSingleMk_v]
  simp only [Category.assoc, Iso.inv_hom_id, Category.comp_id]

/-- The original arrow of every actual native single cocycle is closed. -/
theorem singleCocycleArrow_closed
    (z : Cocycle P.cochainComplex ((singleFunctor C 0).obj Y) (n : ℤ)) :
    P.complex.d (n + 1) n ≫ singleCocycleArrow P n z = 0 := by
  obtain ⟨f, hf, rfl⟩ := Cocycle.toSingleMk_surjective z (-(n : ℤ)) (by simp)
    (-((n + 1 : ℕ) : ℤ)) (by lia)
  rw [singleCocycleArrow_toSingleMk,
    ← cancel_epi (P.cochainComplexXIso (-((n + 1 : ℕ) : ℤ)) (n + 1) rfl).hom]
  simpa only [P.cochainComplex_d _ _ (n + 1) n rfl rfl,
    Category.assoc, Limits.comp_zero] using hf

/-- Zero has the original zero projective arrow. -/
@[simp]
theorem singleCocycleArrow_zero :
    singleCocycleArrow P n (0 : Cocycle P.cochainComplex ((singleFunctor C 0).obj Y) (n : ℤ)) =
      0 := by
  simp only [singleCocycleArrow, Cocycle.coe_zero, Cochain.zero_v,
    Limits.comp_zero, Limits.zero_comp]

/-- The actual projective arrow reader is additive in the native cocycle. -/
theorem singleCocycleArrow_add
    (z z' : Cocycle P.cochainComplex ((singleFunctor C 0).obj Y) (n : ℤ)) :
    singleCocycleArrow P n (z + z') = singleCocycleArrow P n z + singleCocycleArrow P n z' := by
  simp only [singleCocycleArrow, Cocycle.coe_add, Cochain.add_v,
    Preadditive.comp_add, Preadditive.add_comp]

/-- The original arrow reader as an additive map, using the actual native components. -/
def singleCocycleArrowAddHom :
    Cocycle P.cochainComplex ((singleFunctor C 0).obj Y) (n : ℤ) →+ (P.complex.X n ⟶ Y) where
  toFun := singleCocycleArrow P n
  map_zero' := singleCocycleArrow_zero P n
  map_add' := singleCocycleArrow_add P n

@[simp]
theorem singleCocycleArrow_neg
    (z : Cocycle P.cochainComplex ((singleFunctor C 0).obj Y) (n : ℤ)) :
    singleCocycleArrow P n (-z) = -singleCocycleArrow P n z :=
  (singleCocycleArrowAddHom P n).map_neg z

/-- Native coefficient postcomposition is postcomposition of the original projective arrow. -/
theorem singleCocycleArrow_postcomp {Y' : C} (g : Y ⟶ Y')
    (z : Cocycle P.cochainComplex ((singleFunctor C 0).obj Y) (n : ℤ)) :
    singleCocycleArrow P n (z.postcomp ((singleFunctor C 0).map g)) =
      singleCocycleArrow P n z ≫ g := by
  obtain ⟨f, hf, rfl⟩ := Cocycle.toSingleMk_surjective z (-(n : ℤ)) (by simp)
    (-((n + 1 : ℕ) : ℤ)) (by lia)
  rw [← Cocycle.toSingleMk_postcomp, singleCocycleArrow_toSingleMk,
    singleCocycleArrow_toSingleMk]
  exact (Category.assoc _ _ _).symm

/-- An actual compatible resolution lift acts by its original degree-`n` component. -/
theorem singleCocycleArrow_precomp {X' : C} (P' : ProjectiveResolution X') {f : X' ⟶ X}
    (φ : Hom P' P f)
    (z : Cocycle P.cochainComplex ((singleFunctor C 0).obj Y) (n : ℤ)) :
    singleCocycleArrow P' n (z.precomp φ.hom') = φ.hom.f n ≫ singleCocycleArrow P n z := by
  obtain ⟨g, hg, rfl⟩ := Cocycle.toSingleMk_surjective z (-(n : ℤ)) (by simp)
    (-((n + 1 : ℕ) : ℤ)) (by lia)
  rw [← Cocycle.toSingleMk_precomp, singleCocycleArrow_toSingleMk,
    singleCocycleArrow_toSingleMk, φ.hom'_f (-(n : ℤ)) n rfl]
  simp only [Category.assoc, Iso.inv_hom_id_assoc]

section Ext

variable [HasExt.{w} C]

/-- Native ExtMk of the read original arrow has exactly the actual single-cocycle class. -/
theorem extEquivCohomologyClass_extMk_singleCocycle
    (z : Cocycle P.cochainComplex ((singleFunctor C 0).obj Y) (n : ℤ)) :
    P.extEquivCohomologyClass
        (P.extMk (singleCocycleArrow P n z) (n + 1) rfl (singleCocycleArrow_closed P n z)) =
      CohomologyClass.mk z := by
  obtain ⟨f, hf, rfl⟩ := Cocycle.toSingleMk_surjective z (-(n : ℤ)) (by simp)
    (-((n + 1 : ℕ) : ℤ)) (by lia)
  rw [extEquivCohomologyClass_extMk]
  simp only [singleCocycleArrow_toSingleMk, Category.assoc, Iso.hom_inv_id_assoc]

/-- The existing native inverse equivalence is exactly ExtMk of the actual original arrow. -/
theorem extMk_singleCocycle_eq
    (z : Cocycle P.cochainComplex ((singleFunctor C 0).obj Y) (n : ℤ)) :
    P.extMk (singleCocycleArrow P n z) (n + 1) rfl (singleCocycleArrow_closed P n z) =
      P.extEquivCohomologyClass.symm (CohomologyClass.mk z) := by
  apply P.extEquivCohomologyClass.injective
  rw [Equiv.apply_symm_apply]
  exact extEquivCohomologyClass_extMk_singleCocycle P n z

/-- An exact original cocycle-class equality gives equal native ExtMk elements. -/
theorem extMk_singleCocycle_eq_of_mk_eq
    (z z' : Cocycle P.cochainComplex ((singleFunctor C 0).obj Y) (n : ℤ))
    (h : CohomologyClass.mk z = CohomologyClass.mk z') :
    P.extMk (singleCocycleArrow P n z) (n + 1) rfl (singleCocycleArrow_closed P n z) =
      P.extMk (singleCocycleArrow P n z') (n + 1) rfl (singleCocycleArrow_closed P n z') := by
  rw [extMk_singleCocycle_eq, extMk_singleCocycle_eq, h]

/-- Native ExtMk of the actual reader vanishes exactly for an original coboundary class. -/
theorem extMk_singleCocycle_eq_zero_iff
    (z : Cocycle P.cochainComplex ((singleFunctor C 0).obj Y) (n : ℤ)) :
    P.extMk (singleCocycleArrow P n z) (n + 1) rfl (singleCocycleArrow_closed P n z) = 0 ↔
      z ∈ coboundaries P.cochainComplex ((singleFunctor C 0).obj Y) (n : ℤ) := by
  rw [← P.extEquivCohomologyClass.apply_eq_iff_eq,
    extEquivCohomologyClass_extMk_singleCocycle, extEquivCohomologyClass_zero,
    CohomologyClass.mk_eq_zero_iff]

end Ext

section Derived

variable [HasExt.{w} C] [HasDerivedCategory.{t} C]

/-- The actual native inverse cohomology equivalence has its original augmentation roof. -/
theorem extEquivCohomologyClass_symm_hom
    (x : CohomologyClass P.cochainComplex ((singleFunctor C 0).obj Y) (n : ℤ)) :
    (P.extEquivCohomologyClass.symm x).hom =
      inv (DerivedCategory.Q.map P.π') ≫ x.toShiftedHom := by
  obtain ⟨z, rfl⟩ := x.mk_surjective
  simp only [extEquivCohomologyClass_symm_mk_hom,
    DerivedCategory.singleFunctorIsoCompQ, Iso.refl_hom, Iso.refl_inv, NatTrans.id_app,
    Category.id_comp, ShiftedHom.mk₀_comp, CohomologyClass.toShiftedHom_mk]
  let t := ShiftedHom.map (Cocycle.equivHomShift.symm z) DerivedCategory.Q
  change inv (DerivedCategory.Q.map P.π') ≫
      t.comp (ShiftedHom.mk₀ (0 : ℤ) rfl (𝟙 _)) (by simp) =
    inv (DerivedCategory.Q.map P.π') ≫ t
  exact congrArg (fun m => inv (DerivedCategory.Q.map P.π') ≫ m)
    (ShiftedHom.comp_mk₀_id t (0 : ℤ) rfl)

/-- Every specified single-cocycle Ext class has the actual native augmentation reader. -/
theorem extEquivCohomologyClass_symm_after_augmentation
    (x : CohomologyClass P.cochainComplex ((singleFunctor C 0).obj Y) (n : ℤ)) :
    DerivedCategory.Q.map P.π' ≫ (P.extEquivCohomologyClass.symm x).hom = x.toShiftedHom := by
  rw [extEquivCohomologyClass_symm_hom]
  simp only [Category.assoc, IsIso.hom_inv_id_assoc]

end Derived

end CategoryTheory.ProjectiveResolution
