/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.CategoryTheory.Abelian.Ext.DerivedCoyoneda
public import Mathlib.Algebra.Category.Grp.EpiMono
public import Mathlib.CategoryTheory.Abelian.Injective.Extend

/-!
# Degree-zero normalization of the derived Coyoneda comparison

The actual resolution augmentation represents the native degree-zero Ext class. The inverse
canonical derived-Coyoneda comparison therefore sends `Ext.mk₀ f` to the native zero unit of
`Hom(Z,-)` applied to `f`. The comparison and the injective resolution are the native ones.
-/

@[expose] public noncomputable section
set_option autoImplicit false

open CategoryTheory CategoryTheory.Limits Opposite
universe w v u

namespace CochainComplex.HomComplex.Cocycle

variable {C : Type u} [Category.{v} C] [Preadditive C]
  {K L : CochainComplex C ℤ}

/-- A degree-zero morphism gives the native shifted Hom representative of its cocycle. -/
theorem equivHomShift_symm_ofHom (f : K ⟶ L) :
    equivHomShift.symm (ofHom f) = ShiftedHom.mk₀ (0 : ℤ) rfl f := by
  apply equivHomShift.injective
  ext p q hpq
  have h : p = q := by simpa only [add_zero] using hpq
  subst q
  simp [equivHomShift_apply, Cochain.rightUnshift_v, ShiftedHom.mk₀,
    shiftFunctorZero'_eq_shiftFunctorZero, shiftFunctorZero_inv_app_f,
    ofHom_coe, Cochain.ofHom_v]

end CochainComplex.HomComplex.Cocycle

namespace CategoryTheory.InjectiveResolution

variable {C : Type u} [Category.{v} C] [Abelian C] [HasExt.{w} C]
  {Z Q : C} (R : InjectiveResolution Q)

/-- Postcomposing a coefficient map with the actual augmentation gives a zero cocycle. -/
theorem augmentation_zero_cycle (f : Z ⟶ Q) :
    (f ≫ R.ι.f 0) ≫ R.cocomplex.d 0 1 = 0 := by
  rw [Category.assoc, ← R.ι.comm, HomologicalComplex.single_obj_d, zero_comp, comp_zero]

/-- The actual resolution augmentation represents the native degree-zero Ext morphism. -/
theorem extMk_augmentation_zero (f : Z ⟶ Q) :
    R.extMk (f ≫ R.ι.f 0) 1 rfl (R.augmentation_zero_cycle f) =
      Abelian.Ext.mk₀.{w, v, u} f := by
  letI : HasDerivedCategory.{max u v} C := HasDerivedCategory.standard C
  let g : (CochainComplex.singleFunctor C (0 : ℤ)).obj Z ⟶ R.cochainComplex :=
    (CochainComplex.singleFunctor C (0 : ℤ)).map f ≫ R.ι'
  have hc :
      CochainComplex.HomComplex.Cocycle.fromSingleMk
        ((f ≫ R.ι.f 0) ≫ (R.cochainComplexXIso (0 : ℤ) 0 rfl).inv)
        (zero_add (0 : ℤ)) 1 rfl
        (by simp [R.cochainComplex_d 0 1 0 1 rfl rfl,
          reassoc_of% (R.augmentation_zero_cycle f)]) =
      CochainComplex.HomComplex.Cocycle.ofHom g := by
    apply CochainComplex.HomComplex.Cocycle.ext
    apply (CochainComplex.HomComplex.Cochain.fromSingleEquiv (zero_add (0 : ℤ))).injective
    simp only [CochainComplex.HomComplex.Cocycle.fromSingleMk_coe,
      CochainComplex.HomComplex.Cocycle.ofHom_coe,
      CochainComplex.HomComplex.Cochain.fromSingleEquiv_fromSingleMk,
      CochainComplex.HomComplex.Cochain.fromSingleEquiv,
      CochainComplex.HomComplex.Cochain.ofHom_v, g, HomologicalComplex.comp_f]
    rw [R.ι'_f_zero]
    simp [HomologicalComplex.single_map_f_self, Category.assoc]
  apply (Abelian.Ext.homAddEquiv.{max u v, w, v, u}).injective
  change (R.extMk (f ≫ R.ι.f 0) 1 rfl _).hom = (Abelian.Ext.mk₀.{w, v, u} f).hom
  rw [R.extMk_hom, hc, CochainComplex.HomComplex.Cocycle.equivHomShift_symm_ofHom,
    Abelian.Ext.mk₀_hom]
  simp only [ShiftedHom.map_mk₀, ShiftedHom.mk₀_comp_mk₀, g, Functor.map_comp,
    DerivedCategory.singleFunctorIsoCompQ, Iso.refl_hom, Iso.refl_inv, NatTrans.id_app,
    Category.id_comp, Category.comp_id, Category.assoc, IsIso.hom_inv_id, Functor.comp_map]

end CategoryTheory.InjectiveResolution

namespace CategoryTheory.Abelian

variable {C : Type u} [Category.{v} C] [Abelian C]
  [HasInjectiveResolutions C] [HasExt.{v} C]

/-- The inverse canonical derived-Coyoneda comparison preserves the actual zero unit. -/
theorem rightDerivedCoyonedaIsoExtFunctorObj_inv_mk₀ (Z Q : C) (f : Z ⟶ Q) :
    ((rightDerivedCoyonedaIsoExtFunctorObj Z 0).app Q).inv (Ext.mk₀.{v, v, u} f) =
      (preadditiveCoyoneda.obj (op Z)).toRightDerivedZero.app Q f := by
  let R := injectiveResolution Q
  let P : C ⥤ AddCommGrpCat.{v} := preadditiveCoyoneda.obj (op Z)
  let K : CochainComplex AddCommGrpCat.{v} ℕ := (P.mapHomologicalComplex (.up ℕ)).obj R.cocomplex
  let g : Z ⟶ R.cocomplex.X 0 := f ≫ R.ι.f 0
  let hg : g ≫ R.cocomplex.d 0 1 = 0 := R.augmentation_zero_cycle f
  let hE := DerivedCoyoneda.homologyDataExt Z R 0
  let c : hE.K := ⟨g, hg⟩
  have hcycles : hE.cyclesIso.inv c = R.toRightDerivedZero' P f := by
    apply (AddCommGrpCat.mono_iff_injective (K.iCycles 0)).1 (by infer_instance)
    have hleft := ConcreteCategory.congr_hom hE.cyclesIso_inv_comp_iCycles c
    have hright := ConcreteCategory.congr_hom (R.toRightDerivedZero'_comp_iCycles P) f
    change K.iCycles 0 (hE.cyclesIso.inv c) = K.iCycles 0 (R.toRightDerivedZero' P f)
    exact hleft.trans hright.symm
  rw [← R.extMk_augmentation_zero f]
  rw [rightDerivedCoyonedaIsoExtFunctorObj_inv_extMk]
  change (R.isoRightDerivedObj P 0).inv ((K.sc 0).homologyπ (hE.cyclesIso.inv c)) = _
  rw [hcycles]
  exact (ConcreteCategory.congr_hom (R.toRightDerivedZero_eq P) f).symm

end CategoryTheory.Abelian
