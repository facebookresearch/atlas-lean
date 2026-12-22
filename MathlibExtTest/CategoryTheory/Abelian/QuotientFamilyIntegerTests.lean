/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import MathlibExt.CategoryTheory.Abelian.QuotientSubobject
public import MathlibExt.CategoryTheory.Subobject.MonoInf
public import Mathlib.Algebra.Category.ModuleCat.Subobject
public import Mathlib.Algebra.Category.ModuleCat.Kernels
public import Mathlib.Algebra.Category.ModuleCat.Abelian
public import Mathlib.Algebra.Category.ModuleCat.Colimits
public import Mathlib.Data.ZMod.Basic
public import Mathlib.Tactic

/-!
# Integer quotient families with a nonzero order-two class

The cycle families are 2Z and 3Z; their intersection contains the raw integer 6.
The boundary families are 24Z and 36Z, whose sum is 12Z. Reduction modulo12
therefore gives a nonzero order-two quotient class. Neither individual boundary
contains the kernel. Readers are built from the native zero-cokernel comparison
before the family quotient Iso is evaluated. A separate proper mono Z→Z² checks
that the ambient infimum comparison preserves the same raw coordinate.
-/

@[expose] public noncomputable section
open CategoryTheory CategoryTheory.Limits

namespace MathlibExtTest.QuotientFamilyInteger

private abbrev C := ModuleCat.{0} ℤ
private abbrev Z : C := ModuleCat.of ℤ ℤ
private abbrev T : C := ModuleCat.of ℤ (ZMod 12)
private def mult (a : ℤ) : Z ⟶ Z := ModuleCat.ofHom (a • LinearMap.id)
private def q : Z ⟶ T := ModuleCat.ofHom
  { toFun := fun x => (x : ZMod 12)
    map_add' := Int.cast_add
    map_smul' := fun a x => by
      simpa only [RingHom.id_apply, Int.coe_castAddHom] using
        (Int.castAddHom (ZMod 12)).map_zsmul a x }

private lemma q_apply (x : ℤ) : q.hom x = (x : ZMod 12) := rfl

private instance : Epi q := (ModuleCat.epi_iff_surjective q).2 (by
  intro z
  simp only [T, ModuleCat.coe_of] at z
  obtain ⟨x, hx⟩ := ZMod.intCast_surjective z
  exact ⟨x, (q_apply x).trans hx⟩)

private def U (a : ℤ) : Subobject Z :=
  (ModuleCat.subobjectModule Z).symm (LinearMap.range (mult a).hom)
private def zi (i : Fin 2) : ℤ := if i = 0 then 2 else 3
private def bi (i : Fin 2) : ℤ := if i = 0 then 24 else 36
private def Zs (i : Fin 2) : Subobject Z := U (zi i)
private def Bs (i : Fin 2) : Subobject Z := U (bi i)
private abbrev cycles := ⨅ i, Zs i
private abbrev boundaries := ⨆ i, Bs i
private abbrev imageCycles := ⨅ i, (Subobject.exists q).obj (Zs i)
private abbrev imageBoundaries := ⨆ i, (Subobject.exists q).obj (Bs i)

private lemma U_le (a b c : ℤ) (h : a = b * c) : U a ≤ U b := by
  apply (ModuleCat.subobjectModule Z).symm.monotone
  intro z hz
  obtain ⟨x, rfl⟩ := hz
  refine ⟨c * x, ?_⟩
  change b * (c * x) = a * x
  rw [h]
  ring

private lemma kernel_le_U12 : kernelSubobject q ≤ U 12 := by
  have h : (ModuleCat.subobjectModule Z) (kernelSubobject q) ≤
      LinearMap.range (mult 12).hom := by
    intro z hz
    obtain ⟨x, rfl⟩ := hz
    have hx := congrArg (fun k => k.hom x) (kernelSubobject_arrow_comp q)
    have hd : (12 : ℤ) ∣ (kernelSubobject q).arrow.hom x := by
      apply (ZMod.intCast_zmod_eq_zero_iff_dvd _ 12).1
      exact hx
    obtain ⟨a, ha⟩ := hd
    exact ⟨a, ha.symm⟩
  simpa only [U, OrderIso.symm_apply_apply] using
    (ModuleCat.subobjectModule Z).symm.monotone h

private lemma kernel_le_cycles (i : Fin 2) : kernelSubobject q ≤ Zs i := by
  fin_cases i
  · exact kernel_le_U12.trans (U_le 12 2 6 (by norm_num))
  · exact kernel_le_U12.trans (U_le 12 3 4 (by norm_num))

private lemma boundary_le_cycle (j i : Fin 2) : Bs j ≤ Zs i := by
  fin_cases j <;> fin_cases i
  · exact U_le 24 2 12 (by norm_num)
  · exact U_le 24 3 8 (by norm_num)
  · exact U_le 36 2 18 (by norm_num)
  · exact U_le 36 3 12 (by norm_num)

private lemma U12_le_boundaries : U 12 ≤ boundaries := by
  have h : LinearMap.range (mult 12).hom ≤ ⨆ j : Fin 2, LinearMap.range (mult (bi j)).hom := by
    intro z hz
    obtain ⟨x, rfl⟩ := hz
    have h24le : LinearMap.range (mult (bi (0 : Fin 2))).hom ≤
        ⨆ j : Fin 2, LinearMap.range (mult (bi j)).hom := by
      exact le_iSup (fun j : Fin 2 => LinearMap.range (mult (bi j)).hom) 0
    have h36le : LinearMap.range (mult (bi (1 : Fin 2))).hom ≤
        ⨆ j : Fin 2, LinearMap.range (mult (bi j)).hom := by
      exact le_iSup (fun j : Fin 2 => LinearMap.range (mult (bi j)).hom) 1
    have h24 : 24 * x ∈ ⨆ j : Fin 2, LinearMap.range (mult (bi j)).hom := by
      apply h24le
      refine ⟨x, ?_⟩
      norm_num [bi, mult]
    have h36 : 36 * x ∈ ⨆ j : Fin 2, LinearMap.range (mult (bi j)).hom := by
      apply h36le
      refine ⟨x, ?_⟩
      norm_num [bi, mult]
    have he : (mult 12).hom x = 36 * x - 24 * x := by
      simp only [mult, ModuleCat.hom_ofHom, LinearMap.smul_apply, LinearMap.id_apply,
        smul_eq_mul]
      ring
    rw [he]
    exact (⨆ j : Fin 2, LinearMap.range (mult (bi j)).hom).sub_mem h36 h24
  simpa only [U, boundaries, Bs, OrderIso.map_iSup] using
    (ModuleCat.subobjectModule Z).symm.monotone h

private lemma kernel_le_boundaries : kernelSubobject q ≤ boundaries :=
  kernel_le_U12.trans U12_le_boundaries

private lemma U6_le_cycles : U 6 ≤ cycles := by
  change U 6 ≤ ⨅ i : Fin 2, Zs i
  apply le_iInf
  intro i
  fin_cases i
  · exact U_le 6 2 3 (by norm_num)
  · exact U_le 6 3 2 (by norm_num)

private instance rangeSubtypeMono (a : ℤ) :
    Mono (ModuleCat.ofHom (LinearMap.range (mult a).hom).subtype) :=
  ModuleCat.mono_as_hom'_subtype (LinearMap.range (mult a).hom)

/-- The raw unit is lifted into its range using native subtype coordinates. -/
private def intoU (a : ℤ) : Z ⟶ (U a : C) :=
  ModuleCat.ofHom (mult a).hom.rangeRestrict ≫
    (Subobject.underlyingIso (ModuleCat.ofHom (LinearMap.range (mult a).hom).subtype)).inv

private lemma intoU_arrow (a : ℤ) : intoU a ≫ (U a).arrow = mult a := by
  change
    (ModuleCat.ofHom (mult a).hom.rangeRestrict ≫
      (Subobject.underlyingIso (ModuleCat.ofHom (LinearMap.range (mult a).hom).subtype)).inv) ≫
      (Subobject.mk (ModuleCat.ofHom (LinearMap.range (mult a).hom).subtype)).arrow = mult a
  rw [Category.assoc, Subobject.underlyingIso_arrow]
  ext x
  rfl

private def rawSix : Z ⟶ (cycles : C) :=
  intoU 6 ≫ Subobject.ofLE (U 6) cycles U6_le_cycles

private lemma rawSix_arrow : rawSix ≫ cycles.arrow = mult 6 := by
  rw [rawSix, Category.assoc, Subobject.ofLE_arrow, intoU_arrow]

private lemma image_U_zero (a : ℤ) (ha : (12 : ℤ) ∣ a) :
    (Subobject.exists q).obj (U a) = ⊥ := by
  have hcast : (a : ZMod 12) = 0 := (ZMod.intCast_zmod_eq_zero_iff_dvd a 12).2 ha
  have hsub : ModuleCat.ofHom (LinearMap.range (mult a).hom).subtype ≫ q = 0 := by
    ext z
    obtain ⟨x, hx⟩ := z.property
    change (z.val : ZMod 12) = 0
    rw [← hx]
    change ((a * x : ℤ) : ZMod 12) = 0
    rw [Int.cast_mul, hcast, zero_mul]
  have hU : (U a).arrow ≫ q = 0 := by
    change (Subobject.mk (ModuleCat.ofHom (LinearMap.range (mult a).hom).subtype)).arrow ≫ q = 0
    rw [← Subobject.underlyingIso_hom_comp_eq_mk, Category.assoc, hsub, comp_zero]
  rw [Subobject.exists_eq_imageSubobject, hU, imageSubobject_zero]

private lemma imageBoundaries_zero : imageBoundaries = ⊥ := by
  apply le_antisymm
  · change (⨆ j : Fin 2, (Subobject.exists q).obj (Bs j)) ≤ ⊥
    apply iSup_le
    intro j
    fin_cases j
    · exact le_of_eq (image_U_zero 24 (by norm_num))
    · exact le_of_eq (image_U_zero 36 (by norm_num))
  · exact bot_le

private abbrev b := Subobject.ofLE boundaries cycles
  (Subobject.familyBoundary_le_cycle Zs Bs boundary_le_cycle)
private abbrev bbar := Subobject.ofLE imageBoundaries imageCycles
  (Subobject.familyImageBoundary_le_cycle q Zs Bs boundary_le_cycle)

private lemma bbar_zero : bbar = 0 := by
  apply (cancel_mono imageCycles.arrow).1
  rw [Subobject.ofLE_arrow, imageBoundaries_zero, Subobject.bot_arrow, zero_comp]

/-- This reader is earned before the family Iso, from the concrete zero image boundary. -/
private def reader : cokernel bbar ⟶ T :=
  (cokernelIsoOfEq bbar_zero ≪≫ cokernelZeroIsoTarget).hom ≫ imageCycles.arrow

private lemma reader_π : cokernel.π bbar ≫ reader = imageCycles.arrow := by
  simp only [reader, Iso.trans_hom, Category.assoc, π_comp_cokernelIsoOfEq_hom,
    π_comp_cokernelIsoOfEq_hom_assoc, cokernelZeroIsoTarget_hom,
    cokernel.π_desc, cokernel.π_desc_assoc, Category.id_comp]

private def familyIso : cokernel b ≅ cokernel bbar :=
  Subobject.familyQuotientIso q Zs Bs kernel_le_cycles boundary_le_cycle
    (by simpa only [boundaries] using kernel_le_boundaries)
private def rawClass : Z ⟶ cokernel b := rawSix ≫ cokernel.π b

private lemma decoded_raw : rawClass ≫ familyIso.hom ≫ reader = mult 6 ≫ q := by
  have hf : cokernel.π b ≫ familyIso.hom =
      Subobject.familyCycleRestriction q Zs kernel_le_cycles ≫ cokernel.π bbar :=
    Subobject.π_comp_familyQuotientIso_hom q Zs Bs kernel_le_cycles boundary_le_cycle
      (by simpa only [boundaries] using kernel_le_boundaries)
  rw [rawClass]
  calc
    rawSix ≫ cokernel.π b ≫ familyIso.hom ≫ reader =
        rawSix ≫ (cokernel.π b ≫ familyIso.hom) ≫ reader := by
      simp only [Category.assoc]
    _ = rawSix ≫ (Subobject.familyCycleRestriction q Zs kernel_le_cycles ≫ cokernel.π bbar) ≫
        reader := congrArg (fun f => rawSix ≫ f ≫ reader) hf
    _ = mult 6 ≫ q := by
      simp only [Category.assoc, reader_π]
      rw [Subobject.familyCycleRestriction_arrow, ← Category.assoc, rawSix_arrow]

example : reader.hom (familyIso.hom.hom (rawClass.hom 1)) = (6 : ZMod 12) := by
  have h := congrArg (fun f : Z ⟶ T => f.hom 1) decoded_raw
  exact h

example : reader.hom (familyIso.hom.hom (rawClass.hom 1)) ≠ 0 := by
  have h := congrArg (fun f : Z ⟶ T => f.hom 1) decoded_raw
  have hv : reader.hom (familyIso.hom.hom (rawClass.hom 1)) = (6 : ZMod 12) := h
  rw [hv]
  change (6 : ZMod 12) ≠ 0
  decide

example : reader.hom (familyIso.hom.hom (rawClass.hom 2)) = (0 : ZMod 12) := by
  have h := congrArg (fun f : Z ⟶ T => f.hom 2) decoded_raw
  have hv : reader.hom (familyIso.hom.hom (rawClass.hom 2)) = (12 : ZMod 12) := h
  have hz : (12 : ZMod 12) = 0 := by decide
  exact hv.trans hz

example : rawClass.hom 1 ≠ 0 := by
  intro h
  have hh := congrArg (fun f : Z ⟶ T => f.hom 1) decoded_raw
  have hv : reader.hom (familyIso.hom.hom (rawClass.hom 1)) = (6 : ZMod 12) := hh
  rw [h, map_zero, map_zero] at hv
  have hn : (6 : ZMod 12) ≠ 0 := by decide
  exact hn hv.symm

private lemma kernel_not_le_U (a : ℤ) (ha : ¬ a ∣ 12) : ¬ kernelSubobject q ≤ U a := by
  intro h
  have he : (ModuleCat.subobjectModule Z) (kernelSubobject q) ≤ LinearMap.range (mult a).hom := by
    simpa only [U, OrderIso.apply_symm_apply] using (ModuleCat.subobjectModule Z).monotone h
  have hx : (12 : ℤ) ∈ (ModuleCat.subobjectModule Z) (kernelSubobject q) := by
    refine ⟨ModuleCat.toKernelSubobject (f := q) ⟨12, ?_⟩, ?_⟩
    · change q.hom (12 : ℤ) = 0
      rw [q_apply]
      decide
    · exact ModuleCat.toKernelSubobject_arrow _
  obtain ⟨x, hx⟩ := he hx
  apply ha
  refine ⟨x, ?_⟩
  change 12 = a * x
  exact hx.symm

/-- The total-boundary kernel condition is weaker than either individual condition. -/
example : ¬ kernelSubobject q ≤ Bs 0 ∧ ¬ kernelSubobject q ≤ Bs 1 := by
  exact ⟨kernel_not_le_U 24 (by norm_num), kernel_not_le_U 36 (by norm_num)⟩

private abbrev P : C := ModuleCat.of ℤ (ℤ × ℤ)
private def j : Z ⟶ P := ModuleCat.ofHom
  { toFun := fun x => (x, 0), map_add' := fun _ _ => rfl,
    map_smul' := fun a x => by
      simpa only [RingHom.id_apply, Prod.smul_mk, smul_zero] using
        (rfl : (a • x, (0 : ℤ)) = (a • x, (0 : ℤ))) }
private lemma j_apply (x : ℤ) : j.hom x = (x, 0) := rfl
private instance : Mono j := (ModuleCat.mono_iff_injective j).2 (by
  intro x y h
  have hv : (x, (0 : ℤ)) = (y, 0) := h
  exact congrArg Prod.fst hv)

private def monoLift : Z ⟶ ((⨅ i, (Subobject.map j).obj (Zs i) : Subobject P) : C) :=
  rawSix ≫ (Subobject.monoInfImageIso.{1, 0, 0, 1} (C := ModuleCat.{0} ℤ) j Zs).hom

example : (monoLift ≫ (⨅ i, (Subobject.map j).obj (Zs i)).arrow).hom 1 = (6, 0) := by
  rw [monoLift, Category.assoc, Subobject.monoInfImageIso_hom_arrow.{1, 0, 0, 1},
    ← Category.assoc, rawSix_arrow]
  rfl

example : ¬ Epi j := by
  intro h
  letI := h
  let snd : P ⟶ Z := ModuleCat.ofHom (LinearMap.snd ℤ ℤ ℤ)
  have hj : j ≫ snd = 0 := by
    apply ModuleCat.hom_ext
    apply LinearMap.ext
    intro x
    change (j.hom x).2 = 0
    exact congrArg Prod.snd (j_apply x)
  have hs : snd = 0 := (cancel_epi j).1 (by rw [hj, comp_zero])
  have hn : (1 : ℤ) = 0 := congrArg (fun f : P ⟶ Z => f.hom (0, 1)) hs
  exact one_ne_zero hn

end MathlibExtTest.QuotientFamilyInteger
