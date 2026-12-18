/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.CategoryTheory.Abelian.Ext.MixedResolutionClass

/-!
# Original degree-zero morphisms in supplied mixed resolutions

The actual native zero cocycle of a complex map has its original
degree-zero shifted reader. The map P.π′≫single(f)≫I.ι′ therefore
defines a mixed cohomology class before Ext readout, and its reader is
exactly native Ext.mk₀(f).

The proof uses the native zero-shift components and the actual two
augmentations. No auxiliary source injective or target projective model
is required. Intrinsic Ext statements use native standard derived-category
existence inside the proof and retain only explicit HasExt on Abelian C.
-/

@[expose] public noncomputable section

set_option autoImplicit false

open CategoryTheory CategoryTheory.Abelian CategoryTheory.Limits
open CochainComplex CochainComplex.HomComplex

universe u v w t

private theorem equivHomShift_ofHom_zero
    {C : Type u} [Category.{v} C] [Preadditive C] {F G : CochainComplex C ℤ}
    (f : F ⟶ G) :
    Cocycle.equivHomShift.symm (Cocycle.ofHom f) = ShiftedHom.mk₀ 0 rfl f := by
  ext i
  simp only [Cocycle.equivHomShift_symm_apply, Cocycle.homOf_f, Cocycle.rightShift_coe]
  rw [Cochain.rightShift_v _ 0 0 (zero_add 0) i i (add_zero i) i (add_zero i)]
  have hv : (((Cocycle.ofHom f : Cocycle F G 0) : Cochain F G 0).v i i (add_zero i)) =
      f.f i := by
    exact Cochain.ofHom_v f i
  refine (congrArg (fun q : F.X i ⟶ G.X i =>
    q ≫ (G.shiftFunctorObjXIso 0 i i (add_zero i).symm).inv) hv).trans ?_
  simp [ShiftedHom.mk₀, CategoryTheory.shiftFunctorZero'_eq_shiftFunctorZero, CochainComplex.shiftFunctorZero_inv_app_f,
    CochainComplex.shiftFunctorObjXIso, HomologicalComplex.XIsoOfEq]

namespace CochainComplex.HomComplex.CohomologyClass

variable {C : Type u} [Category.{v} C] [Abelian C] [HasDerivedCategory.{t} C]
  {F G : CochainComplex C ℤ}

/-- An actual native complex-map cocycle has the original degree-zero shifted reader. -/
theorem toShiftedHom_mk_ofHom (f : F ⟶ G) :
    (mk (Cocycle.ofHom f)).toShiftedHom = ShiftedHom.mk₀ 0 rfl (DerivedCategory.Q.map f) := by
  rw [toShiftedHom_mk, equivHomShift_ofHom_zero, ShiftedHom.map_mk₀]

end CochainComplex.HomComplex.CohomologyClass

private theorem mk₀_pre_post {D : Type*} [Category* D] [HasShift D ℤ]
    {X X' Y Y' : D} (r : X' ⟶ X) (f : X ⟶ Y) (s : Y ⟶ Y') :
    r ≫ ShiftedHom.mk₀ 0 rfl f ≫ s⟦(0 : ℤ)⟧' = ShiftedHom.mk₀ 0 rfl (r ≫ f ≫ s) := by
  let p : ShiftedHom X' Y (0 : ℤ) :=
    (ShiftedHom.mk₀ 0 rfl r).comp (ShiftedHom.mk₀ 0 rfl f) rfl
  have hp : p = r ≫ ShiftedHom.mk₀ 0 rfl f :=
    ShiftedHom.mk₀_comp 0 rfl r (ShiftedHom.mk₀ 0 rfl f)
  calc
    _ = (r ≫ ShiftedHom.mk₀ 0 rfl f) ≫ s⟦(0 : ℤ)⟧' := (Category.assoc _ _ _).symm
    _ = p ≫ s⟦(0 : ℤ)⟧' := congrArg (fun q => q ≫ s⟦(0 : ℤ)⟧') hp.symm
    _ = p.comp (ShiftedHom.mk₀ 0 rfl s) rfl := (ShiftedHom.comp_mk₀ p 0 rfl s).symm
    _ = (ShiftedHom.mk₀ 0 rfl (r ≫ f)).comp (ShiftedHom.mk₀ 0 rfl s) rfl := by
      dsimp only [p]
      rw [ShiftedHom.mk₀_comp_mk₀]
    _ = ShiftedHom.mk₀ 0 rfl ((r ≫ f) ≫ s) :=
      ShiftedHom.mk₀_comp_mk₀ (r ≫ f) s rfl rfl rfl
    _ = _ := congrArg (ShiftedHom.mk₀ 0 rfl) (Category.assoc r f s)

namespace CategoryTheory.ProjectiveResolution

variable {C : Type u} [Category.{v} C] [Abelian C] [HasExt.{w} C]
  {X Y : C} (P : ProjectiveResolution X) (I : InjectiveResolution Y)

/-- The original arrow defines its actual mixed zero class before applying any Ext reader. -/
def mixedMapClass (f : X ⟶ Y) :
    CohomologyClass P.cochainComplex I.cochainComplex (0 : ℤ) :=
  CohomologyClass.mk (Cocycle.ofHom (P.π' ≫ (singleFunctor C 0).map f ≫ I.ι'))

/-- The actual two-augmentation zero class reads exactly the original native Ext.mk₀ arrow. -/
theorem mixedMapClass_ext_read (f : X ⟶ Y) :
    mixedExtClass P I 0 (mixedMapClass P I f) = Ext.mk₀ f := by
  letI := HasDerivedCategory.standard C
  apply Ext.ext
  rw [mixedExtClass_hom]
  change inv (DerivedCategory.Q.map P.π') ≫
    (CohomologyClass.mk
      (Cocycle.ofHom (P.π' ≫ (singleFunctor C 0).map f ≫ I.ι'))).toShiftedHom ≫
        (inv (DerivedCategory.Q.map I.ι'))⟦(0 : ℤ)⟧' = _
  rw [CohomologyClass.toShiftedHom_mk_ofHom, mk₀_pre_post, Ext.mk₀_hom]
  congr 1
  simp only [Functor.map_comp, Category.assoc, IsIso.inv_hom_id_assoc,
    IsIso.hom_inv_id, Category.comp_id]
  exact DerivedCategory.Q_map_single_map (C := C) (n := 0) (f := f)

end CategoryTheory.ProjectiveResolution
