/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import MathlibExt.CategoryTheory.Abelian.QuotientFamilyNaturality
public import MathlibExt.CategoryTheory.Subobject.FamilyMapLinear
public import MathlibExt.CategoryTheory.Subobject.MonoFamilyQuotientNaturality
public import Mathlib.Algebra.Category.ModuleCat.Subobject
public import Mathlib.Algebra.Category.ModuleCat.Kernels
public import Mathlib.Algebra.Category.ModuleCat.Abelian
public import Mathlib.Algebra.Category.ModuleCat.Colimits
public import Mathlib.Data.ZMod.Basic
public import Mathlib.Tactic

/-!
# Actual coefficient maps on integer family quotients

The source quotient has cycles2Z/4Z and boundaries16Z/48Z. The target uses
boundaries8Z/24Z, with the same cycles. Reduction16→8 sends the nonzero raw4
class to the nonzero raw4 class. Scalar2 sends the order-four source class to
another nonzero class while annihilating the order-two target class.

A second square uses the proper mono x↦(x,0), the mono x↦(2x,3x), and ambient
matrix [[4,1],[6,2]], with source multiplication by2. The actual intersection
map sends the raw4 coordinate to(16,24). Inputs and readers are constructed
before any comparison or naturality theorem is used.
-/

@[expose] public noncomputable section
open CategoryTheory CategoryTheory.Limits
open CategoryTheory.Subobject

namespace MathlibExtTest.FamilyNaturalityInteger

private abbrev C := ModuleCat.{0} ℤ
private abbrev Z : C := ModuleCat.of ℤ ℤ
private abbrev T (n : ℕ) : C := ModuleCat.of ℤ (ZMod n)
private def mult (a : ℤ) : Z ⟶ Z := ModuleCat.ofHom (a • LinearMap.id)
private lemma mult_apply (a x : ℤ) : (mult a).hom x = a * x := rfl
private def q (n : ℕ) : Z ⟶ T n := ModuleCat.ofHom
  { toFun := fun x => (x : ZMod n), map_add' := Int.cast_add
    map_smul' := fun a x => by
      simpa only [RingHom.id_apply, Int.coe_castAddHom] using (Int.castAddHom (ZMod n)).map_zsmul a x }
private instance q_epi (n : ℕ) : Epi (q n) := by
  constructor
  intro A f g h
  apply ModuleCat.hom_ext
  ext z
  simp only [T, ModuleCat.coe_of] at z
  obtain ⟨x, hx⟩ := ZMod.intCast_surjective z
  have hh := congrArg (fun k => k.hom x) h
  simpa only [ModuleCat.hom_comp, LinearMap.comp_apply, q, ModuleCat.hom_ofHom, hx] using hh

private def U (a : ℤ) : Subobject Z :=
  (ModuleCat.subobjectModule Z).symm (LinearMap.range (mult a).hom)
private def Zs (i : Fin 2) : Subobject Z := U (if i = 0 then 2 else 4)
private def Bs (n : ℕ) (j : Fin 2) : Subobject Z := U (if j = 0 then n else 3 * n)
private abbrev cycles := ⨅ i, Zs i
private abbrev boundaries (n : ℕ) := ⨆ j, Bs n j
private abbrev imageCycles (n : ℕ) := ⨅ i, («exists» (q n)).obj (Zs i)
private abbrev imageBoundaries (n : ℕ) := ⨆ j, («exists» (q n)).obj (Bs n j)

private lemma U_le (a b c : ℤ) (h : a = b * c) : U a ≤ U b := by
  apply (ModuleCat.subobjectModule Z).symm.monotone
  intro z hz
  obtain ⟨x, rfl⟩ := hz
  refine ⟨c * x, ?_⟩
  change b * (c * x) = a * x
  rw [h]
  ring

private lemma cycles_raw4 : U 4 ≤ cycles := by
  apply le_iInf
  intro i
  fin_cases i
  · exact U_le 4 2 2 (by norm_num)
  · exact le_rfl

private lemma kernel_le_U (n : ℕ) : kernelSubobject (q n) ≤ U n := by
  have h : (ModuleCat.subobjectModule Z) (kernelSubobject (q n)) ≤
      LinearMap.range (mult n).hom := by
    intro z hz
    obtain ⟨x, rfl⟩ := hz
    have hx := congrArg (fun k => k.hom x) (kernelSubobject_arrow_comp (q n))
    obtain ⟨a, ha⟩ := (ZMod.intCast_zmod_eq_zero_iff_dvd _ n).1 hx
    exact ⟨a, ha.symm⟩
  simpa only [U, OrderIso.symm_apply_apply] using
    (ModuleCat.subobjectModule Z).symm.monotone h

private lemma kernel_cycles16 (i : Fin 2) : kernelSubobject (q 16) ≤ Zs i := by
  fin_cases i
  · exact (kernel_le_U 16).trans (U_le 16 2 8 (by norm_num))
  · exact (kernel_le_U 16).trans (U_le 16 4 4 (by norm_num))
private lemma kernel_cycles8 (i : Fin 2) : kernelSubobject (q 8) ≤ Zs i := by
  fin_cases i
  · exact (kernel_le_U 8).trans (U_le 8 2 4 (by norm_num))
  · exact (kernel_le_U 8).trans (U_le 8 4 2 (by norm_num))

private lemma boundary_cycles16 (j i : Fin 2) : Bs 16 j ≤ Zs i := by
  fin_cases j <;> fin_cases i
  · exact U_le 16 2 8 (by norm_num)
  · exact U_le 16 4 4 (by norm_num)
  · exact U_le 48 2 24 (by norm_num)
  · exact U_le 48 4 12 (by norm_num)
private lemma boundary_cycles8 (j i : Fin 2) : Bs 8 j ≤ Zs i := by
  fin_cases j <;> fin_cases i
  · exact U_le 8 2 4 (by norm_num)
  · exact U_le 8 4 2 (by norm_num)
  · exact U_le 24 2 12 (by norm_num)
  · exact U_le 24 4 6 (by norm_num)

private lemma kernel_boundaries (n : ℕ) : kernelSubobject (q n) ≤ boundaries n :=
  (kernel_le_U n).trans (le_iSup (Bs n) (0 : Fin 2))

private instance rangeSubtypeMono (a : ℤ) :
    Mono (ModuleCat.ofHom (LinearMap.range (mult a).hom).subtype) :=
  ModuleCat.mono_as_hom'_subtype (LinearMap.range (mult a).hom)

private def rawIntoU (a : ℤ) : Z ⟶ (U a : C) :=
  ModuleCat.ofHom (mult a).hom.rangeRestrict ≫
    (Subobject.underlyingIso (ModuleCat.ofHom (LinearMap.range (mult a).hom).subtype)).inv
private lemma rawIntoU_arrow (a : ℤ) : rawIntoU a ≫ (U a).arrow = mult a := by
  change
    (ModuleCat.ofHom (mult a).hom.rangeRestrict ≫
      (Subobject.underlyingIso (ModuleCat.ofHom (LinearMap.range (mult a).hom).subtype)).inv) ≫
      (Subobject.mk (ModuleCat.ofHom (LinearMap.range (mult a).hom).subtype)).arrow = mult a
  rw [Category.assoc, Subobject.underlyingIso_arrow]
  ext x
  rfl
private def raw4 : Z ⟶ (cycles : C) := rawIntoU 4 ≫ ofLE _ _ cycles_raw4
private lemma raw4_arrow : raw4 ≫ cycles.arrow = mult 4 := by
  rw [raw4, Category.assoc, ofLE_arrow, rawIntoU_arrow]

private lemma image_U_zero (n : ℕ) (a : ℤ) (ha : (n : ℤ) ∣ a) :
    («exists» (q n)).obj (U a) = ⊥ := by
  have hcast : (a : ZMod n) = 0 := (ZMod.intCast_zmod_eq_zero_iff_dvd a n).2 ha
  have hsub : ModuleCat.ofHom (LinearMap.range (mult a).hom).subtype ≫ q n = 0 := by
    ext z
    obtain ⟨x, hx⟩ := z.property
    change (z.val : ZMod n) = 0
    rw [← hx]
    change ((a * x : ℤ) : ZMod n) = 0
    rw [Int.cast_mul, hcast, zero_mul]
  have hU : (U a).arrow ≫ q n = 0 := by
    change (Subobject.mk (ModuleCat.ofHom (LinearMap.range (mult a).hom).subtype)).arrow ≫ q n = 0
    rw [← Subobject.underlyingIso_hom_comp_eq_mk, Category.assoc, hsub, comp_zero]
  rw [exists_eq_imageSubobject, hU, imageSubobject_zero]
private lemma imageBoundary_zero (n : ℕ) : imageBoundaries n = ⊥ := by
  apply le_antisymm
  · apply iSup_le
    intro j
    fin_cases j
    · exact le_of_eq (image_U_zero n n (dvd_refl _))
    · exact le_of_eq (image_U_zero n (3 * n) (by use 3; ring))
  · exact bot_le

private abbrev bs16 := ofLE _ _ (sum_le_intersection (Bs 16) Zs boundary_cycles16)
private abbrev bs8 := ofLE _ _ (sum_le_intersection (Bs 8) Zs boundary_cycles8)
private abbrev bt16 := ofLE _ _ (familyImageBoundary_le_cycle (q 16) Zs (Bs 16) boundary_cycles16)
private abbrev bt8 := ofLE _ _ (familyImageBoundary_le_cycle (q 8) Zs (Bs 8) boundary_cycles8)
private lemma bt_zero (n : ℕ) (h : ∀ j i, Bs n j ≤ Zs i) :
    ofLE _ _ (familyImageBoundary_le_cycle (q n) Zs (Bs n) h) = 0 := by
  apply (cancel_mono (imageCycles n).arrow).1
  rw [ofLE_arrow, imageBoundary_zero, Subobject.bot_arrow, zero_comp]
private def reader16 : cokernel bt16 ⟶ T 16 :=
  (cokernelIsoOfEq (bt_zero 16 boundary_cycles16) ≪≫ cokernelZeroIsoTarget).hom ≫
    (imageCycles 16).arrow
private def reader8 : cokernel bt8 ⟶ T 8 :=
  (cokernelIsoOfEq (bt_zero 8 boundary_cycles8) ≪≫ cokernelZeroIsoTarget).hom ≫
    (imageCycles 8).arrow
private lemma reader16_π : cokernel.π bt16 ≫ reader16 = (imageCycles 16).arrow := by
  simp only [reader16, Iso.trans_hom, Category.assoc, π_comp_cokernelIsoOfEq_hom,
    cokernelZeroIsoTarget_hom, cokernel.π_desc, Category.id_comp]
private lemma reader8_π : cokernel.π bt8 ≫ reader8 = (imageCycles 8).arrow := by
  simp only [reader8, Iso.trans_hom, Category.assoc, π_comp_cokernelIsoOfEq_hom,
    cokernelZeroIsoTarget_hom, cokernel.π_desc, Category.id_comp]

private def iso16 := familyQuotientIso (q 16) Zs (Bs 16) kernel_cycles16
  boundary_cycles16 (kernel_boundaries 16)
private def iso8 := familyQuotientIso (q 8) Zs (Bs 8) kernel_cycles8
  boundary_cycles8 (kernel_boundaries 8)
private def rawClass16 : Z ⟶ cokernel bs16 := raw4 ≫ cokernel.π bs16
private def rawClass8 : Z ⟶ cokernel bs8 := raw4 ≫ cokernel.π bs8

private def reduction : T 16 ⟶ T 8 := ModuleCat.ofHom
  (ZMod.castHom (by norm_num : 8 ∣ 16) (ZMod 8)).toAddMonoidHom.toIntLinearMap
private lemma reduction_square : q 16 ≫ reduction = 𝟙 Z ≫ q 8 := by
  ext x
  simp [q, reduction, ZMod.cast_intCast]
private lemma boundary_preserves_reduction (j : Fin 2) : («exists» (𝟙 Z)).obj (Bs 16 j) ≤ Bs 8 j := by
  rw [exists_iso_map, map_id]
  fin_cases j
  · exact U_le 16 8 2 (by norm_num)
  · exact U_le 48 24 2 (by norm_num)

private def sourceReduction := familyCokernelMap (𝟙 Z) (Bs 16) Zs (Bs 8) Zs
  boundary_cycles16 boundary_cycles8 boundary_preserves_reduction (fun i => identity_preserves (Zs i))
private def targetReduction := familyCokernelMap reduction
  (fun j => («exists» (q 16)).obj (Bs 16 j)) (fun i => («exists» (q 16)).obj (Zs i))
  (fun j => («exists» (q 8)).obj (Bs 8 j)) (fun i => («exists» (q 8)).obj (Zs i))
  (fun j i => («exists» (q 16)).monotone (boundary_cycles16 j i))
  (fun j i => («exists» (q 8)).monotone (boundary_cycles8 j i))
  (fun j => image_square_preserves (q 16) (q 8) (𝟙 Z) reduction reduction_square
    (Bs 16 j) (Bs 8 j) (boundary_preserves_reduction j))
  (fun i => image_square_preserves (q 16) (q 8) (𝟙 Z) reduction reduction_square
    (Zs i) (Zs i) (identity_preserves (Zs i)))

example : sourceReduction ≫ iso8.hom = iso16.hom ≫ targetReduction := by
  exact familyQuotientIso_naturality (q 16) (q 8) (𝟙 Z) reduction reduction_square
    Zs (Bs 16) Zs (Bs 8) kernel_cycles16 kernel_cycles8 boundary_cycles16 boundary_cycles8
    (kernel_boundaries 16) (kernel_boundaries 8) (fun i => identity_preserves (Zs i))
    boundary_preserves_reduction

private lemma decoded16 : rawClass16 ≫ iso16.hom ≫ reader16 = mult 4 ≫ q 16 := by
  rw [rawClass16, Category.assoc, π_comp_familyQuotientIso_hom, Category.assoc,
    reader16_π, familyCycleRestriction_arrow, ← Category.assoc, raw4_arrow]
private lemma decoded8 : rawClass8 ≫ iso8.hom ≫ reader8 = mult 4 ≫ q 8 := by
  rw [rawClass8, Category.assoc, π_comp_familyQuotientIso_hom, Category.assoc,
    reader8_π, familyCycleRestriction_arrow, ← Category.assoc, raw4_arrow]

example : reader16.hom (iso16.hom.hom (rawClass16.hom 1)) = (4 : ZMod 16) ∧
    reader8.hom (iso8.hom.hom (rawClass8.hom 1)) = (4 : ZMod 8) := by
  exact ⟨congrArg (fun f => f.hom 1) decoded16, congrArg (fun f => f.hom 1) decoded8⟩

private lemma scalar_preserves_U (a b : ℤ) : («exists» (mult a)).obj (U b) ≤ U b := by
  apply exists_le_of_comm (mult a)
    (ModuleCat.ofHom ((a : ℤ) • LinearMap.id) : (U b : C) ⟶ (U b : C))
  ext x
  rfl
private def end16 (a : ℤ) := familyCokernelMap (mult a) (Bs 16) Zs (Bs 16) Zs
  boundary_cycles16 boundary_cycles16
  (fun j => scalar_preserves_U a _) (fun i => scalar_preserves_U a _)
private lemma end16_π (a : ℤ) : cokernel.π bs16 ≫ end16 a =
    infMap (mult a) Zs Zs (fun i => scalar_preserves_U a _) ≫ cokernel.π bs16 :=
  familyCokernelMap_π _ _ _ _ _ _ _ _ _

example : end16 2 ≫ end16 3 = end16 6 := by
  rw [← familyCokernelMap_comp]
  congr 1
  apply ModuleCat.hom_ext
  ext x
  simp only [ModuleCat.hom_comp, LinearMap.comp_apply, mult_apply]
  ring

private lemma end16_id : end16 1 = 𝟙 (cokernel bs16) := by
  change familyCokernelMap (mult 1) _ _ _ _ _ _ _ _ = _
  have hm : mult 1 = 𝟙 Z := by ext x; rfl
  rw [hm]
  exact familyCokernelMap_id _ _ _
private lemma end16_scalar (a : ℤ) : end16 a = a • 𝟙 (cokernel bs16) := by
  have hm : mult a = a • 𝟙 Z := rfl
  change familyCokernelMap (mult a) _ _ _ _ _ _ _ _ = _
  rw [hm, familyCokernelMap_smul, familyCokernelMap_id]

example : reader16.hom (iso16.hom.hom ((end16 2).hom (rawClass16.hom 1))) = (8 : ZMod 16) := by
  rw [end16_scalar]
  have hd := congrArg (fun f : Z ⟶ T 16 => f.hom 2) decoded16
  simpa only [ModuleCat.hom_smul, LinearMap.smul_apply, ModuleCat.hom_id,
    LinearMap.id_apply, map_zsmul] using hd

private abbrev P : C := ModuleCat.of ℤ (ℤ × ℤ)
private def j : Z ⟶ P := ModuleCat.ofHom
  { toFun := fun x => (x, 0), map_add' := fun _ _ => rfl,
    map_smul' := fun a x => by
      simpa only [RingHom.id_apply, Prod.smul_mk, smul_zero] using
        (rfl : (a • x, (0 : ℤ)) = (a • x, (0 : ℤ))) }
private def j' : Z ⟶ P := ModuleCat.ofHom
  { toFun := fun x => (2*x, 3*x), map_add' := by intros; ext <;> ring
    map_smul' := by
      intro a x
      simp only [RingHom.id_apply, Prod.smul_mk, smul_eq_mul]
      ext <;> ring }
private def matrix : P ⟶ P := ModuleCat.ofHom
  { toFun := fun x => (4*x.1+x.2, 6*x.1+2*x.2), map_add' := by intros; ext <;> ring
    map_smul' := by
      intro a x
      simp only [RingHom.id_apply, Prod.smul_mk, smul_eq_mul]
      ext <;> ring }
private lemma j_apply (x : ℤ) : j.hom x = (x, 0) := rfl
private lemma j'_apply (x : ℤ) : j'.hom x = (2*x, 3*x) := rfl
private lemma matrix_apply (x : ℤ × ℤ) : matrix.hom x = (4*x.1+x.2, 6*x.1+2*x.2) := rfl
private instance : Mono j := by
  constructor
  intro A f g h
  apply ModuleCat.hom_ext
  ext x
  simpa only [ModuleCat.hom_comp, LinearMap.comp_apply, j_apply] using
    congrArg Prod.fst (congrArg (fun k => k.hom x) h)
private instance : Mono j' := by
  constructor
  intro A f g h
  apply ModuleCat.hom_ext
  ext x
  apply mul_left_cancel₀ (by norm_num : (2 : ℤ) ≠ 0)
  simpa only [ModuleCat.hom_comp, LinearMap.comp_apply, j'_apply] using
    congrArg Prod.fst (congrArg (fun k => k.hom x) h)
private lemma matrix_square : j ≫ matrix = mult 2 ≫ j' := by
  apply ModuleCat.hom_ext
  ext x
  simp only [ModuleCat.hom_comp, LinearMap.comp_apply, j_apply, j'_apply,
    matrix_apply, mult_apply]
  ext <;> ring

private def monoSource := monoInfImageIso.{1, 0, 0, 1} (C := ModuleCat.{0} ℤ) j Zs
private def monoTarget := monoInfImageIso.{1, 0, 0, 1} (C := ModuleCat.{0} ℤ) j' Zs
private def onCycles := infMap (mult 2) Zs Zs (fun i => scalar_preserves_U 2 _)
private def onImages := monoImageInfMap j j' (mult 2) matrix matrix_square Zs Zs
  (fun i => scalar_preserves_U 2 _)

example : onCycles ≫ monoTarget.hom = monoSource.hom ≫ onImages := by
  exact monoInfImageIso_naturality j j' (mult 2) matrix matrix_square Zs Zs
    (fun i => scalar_preserves_U 2 _)

example : (raw4 ≫ onCycles ≫ monoTarget.hom ≫ (⨅ i, (map j').obj (Zs i)).arrow).hom 1 = (16,24) := by
  rw [Category.assoc, Category.assoc, monoInfImageIso_hom_arrow.{1, 0, 0, 1},
    ← Category.assoc, infMap_arrow, ← Category.assoc, raw4_arrow]
  rfl

end MathlibExtTest.FamilyNaturalityInteger
