/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Algebra.Homology.MixedComplex.Coefficients
public import MathlibExt.Algebra.Homology.MixedComplex.CoefficientAssociator
public import Mathlib.Data.ZMod.Basic
public import Mathlib.Algebra.Module.ULift
public meta import Mathlib.Tactic.NormNum

/-!
# Weighted mixed operators with a torsion coefficient

The degree-zero mixed operator is the identity and the other mixed components vanish.
A map with degree-zero coefficient 2 and successor coefficient 4 lands in the target whose
mixed operator is doubled. Tensoring with ZMod 3 keeps a nonzero unit tensor. The two map
coefficients, the doubled target operator, its negative, and the actual SBI boundary on the
unit class have independently specified values.
-/

@[expose] public section
noncomputable section

open CategoryTheory CategoryTheory.Limits CategoryTheory.Preadditive
open scoped TensorProduct

namespace MathlibExtTest.MixedCoefficientWeights

private abbrev V := ModuleCat.of ℤ ℤ
private def Z : ChainComplex (ModuleCat ℤ) ℕ :=
  ChainComplex.of (fun _ => V) (fun _ => 0) (fun _ => by simp)

private theorem Z_d_zero (i j : ℕ) : Z.d i j = 0 := by
  simp [Z, ChainComplex.of.d]

private def K : MixedComplex (ModuleCat ℤ) where
  underlying := Z
  B n := if n = 0 then 𝟙 V else 0
  B_sq n := by simp
  B_b_zero := by rw [Z_d_zero]; simp
  anticomm n := by rw [Z_d_zero, Z_d_zero]; simp

private def weighted : K ⟶ (MixedComplex.rescaleBFunctor 2).obj K where
  underlying := ChainComplex.ofHom
    (fun n => if n = 0 then (2 : ℤ) • 𝟙 V else (4 : ℤ) • 𝟙 V)
    (by intro n; rw [Z_d_zero, Z_d_zero]; simp)
  comm_B' n := by
    by_cases hn : n = 0
    · subst n
      change ((2 : ℤ) • 𝟙 V) ≫ ((2 : ℤ) • 𝟙 V) = 𝟙 V ≫ ((4 : ℤ) • 𝟙 V)
      simp only [comp_zsmul, zsmul_comp, Category.id_comp, Category.comp_id]
      norm_num [smul_smul]
    · simp [K, MixedComplex.rescaleBFunctor, hn]

private theorem weighted_zero (x : ℤ) : (weighted.underlying.f 0).hom x = 2 * x := by
  change ((2 : ℤ) • (𝟙 V)).hom x = _
  simp

private theorem weighted_one (x : ℤ) : (weighted.underlying.f 1).hom x = 4 * x := by
  change ((4 : ℤ) • (𝟙 V)).hom x = _
  simp

private abbrev M := ModuleCat.of ℤ (ZMod 3)
private abbrev L := ((MixedComplex.coefficientFunctor ℤ).obj M).obj K
private abbrev D := ((MixedComplex.coefficientSBIFunctor ℤ).obj M).obj K
private def tensorUnit (n : ℕ) : L.underlying.X n := (1 : ZMod 3) ⊗ₜ[ℤ] (1 : ℤ)
private abbrev read := TensorProduct.rid ℤ (ZMod 3)
private abbrev readMap := ModuleCat.ofHom read.toLinearMap
private def weightedM : L ⟶ (MixedComplex.rescaleBFunctor 2).obj L :=
  ((ModuleCat.tensorBifunctorAt ℤ).obj M).mapRescaledMixedComplexHom 2 weighted

private theorem tensorUnit_read (n : ℕ) : read (tensorUnit n) = 1 := by
  simp [tensorUnit, read]

example : read (tensorUnit 0) = 1 := tensorUnit_read 0

example : tensorUnit 0 ≠ 0 := by
  intro h
  have hz := congrArg read h
  rw [tensorUnit_read, map_zero] at hz
  norm_num at hz

private theorem B_zero_value : read ((L.B 0).hom (tensorUnit 0)) = 1 := by
  rw [tensorUnit]
  rw [MixedComplex.coefficientFunctor_B_tmul]
  change read ((1 : ZMod 3) ⊗ₜ[ℤ] (1 : ℤ)) = 1
  simp [read]

example : read ((L.B 0).hom (tensorUnit 0)) = 1 := B_zero_value

example : read ((((MixedComplex.rescaleBFunctor (-1)).obj L).B 0).hom (tensorUnit 0)) = 2 := by
  rw [MixedComplex.rescaleBFunctor_obj_B, ModuleCat.hom_zsmul, LinearMap.smul_apply,
    map_zsmul, B_zero_value]
  norm_num

example : read ((((MixedComplex.rescaleBFunctor 0).obj L).B 0).hom (tensorUnit 0)) = 0 := by
  simp

private theorem weightedM_zero_tensor :
    (weightedM.underlying.f 0).hom (tensorUnit 0) = (1 : ZMod 3) ⊗ₜ[ℤ] (2 : ℤ) := by
  rw [tensorUnit, MixedComplex.coefficientFunctor_mapRescaledHom_f_tmul, weighted_zero]
  norm_num

private theorem weightedM_one_tensor :
    (weightedM.underlying.f 1).hom (tensorUnit 1) = (1 : ZMod 3) ⊗ₜ[ℤ] (4 : ℤ) := by
  rw [tensorUnit, MixedComplex.coefficientFunctor_mapRescaledHom_f_tmul, weighted_one]
  norm_num

example : read ((weightedM.underlying.f 0).hom (tensorUnit 0)) = 2 := by
  rw [weightedM_zero_tensor]
  norm_num [read]

example : read ((weightedM.underlying.f 1).hom (tensorUnit 1)) = 1 := by
  rw [weightedM_one_tensor]
  norm_num [read]

example : read ((((MixedComplex.rescaleBFunctor 2).obj L).B 0).hom
    ((weightedM.underlying.f 0).hom (tensorUnit 0))) = 1 := by
  rw [weightedM_zero_tensor, MixedComplex.rescaleBFunctor_obj_B, ModuleCat.hom_zsmul,
    LinearMap.smul_apply, map_zsmul, MixedComplex.coefficientFunctor_B_tmul]
  change (2 : ℤ) • read ((1 : ZMod 3) ⊗ₜ[ℤ] (2 : ℤ)) = 1
  norm_num [read]

example : read ((weightedM.underlying.f 1).hom ((L.B 0).hom (tensorUnit 0))) = 1 := by
  rw [MixedComplex.coefficientFunctor_B_tmul]
  change read ((weightedM.underlying.f 1).hom (tensorUnit 1)) = 1
  rw [weightedM_one_tensor]
  norm_num [read]

example : read (((((MixedComplex.coefficientFunctor ℤ).map ((2 : ℤ) • 𝟙 M)).app K).underlying.f 0).hom
    (tensorUnit 0)) = 2 := by
  rw [MixedComplex.coefficientFunctor_map_f_tmul]
  change read (((2 : ℤ) • (1 : ZMod 3)) ⊗ₜ[ℤ] (1 : ℤ)) = 2
  norm_num [read]

example : read (((((MixedComplex.coefficientFunctor ℤ).obj M).map ((3 : ℤ) • 𝟙 K)).underlying.f 0).hom
    (tensorUnit 0)) = 0 := by
  rw [MixedComplex.coefficientFunctor_obj_map_f_tmul]
  change read ((1 : ZMod 3) ⊗ₜ[ℤ] (3 : ℤ)) = 0
  norm_num [read]

private theorem L_d_zero (i j : ℕ) : L.underlying.d i j = 0 := by
  change ((ModuleCat.tensorBifunctorAt ℤ).obj M).map (Z.d i j) = 0
  rw [Z_d_zero, Functor.map_zero]

private instance (n : ℕ) : IsIso (L.underlying.iCycles n) :=
  L.underlying.isIso_iCycles n ((ComplexShape.down ℕ).next n) rfl (L_d_zero n _)

private instance (n : ℕ) : IsIso (L.underlying.homologyπ n) :=
  L.underlying.isIso_homologyπ ((ComplexShape.down ℕ).prev n) n rfl (L_d_zero _ n)

private def classAt (n : ℕ) : L.underlying.X n ⟶ L.underlying.homology n :=
  (asIso (L.underlying.iCycles n)).inv ≫ (asIso (L.underlying.homologyπ n)).hom

private def readClass (n : ℕ) : L.underlying.homology n ⟶ M :=
  (asIso (L.underlying.homologyπ n)).inv ≫ (asIso (L.underlying.iCycles n)).hom ≫ readMap

private theorem classAt_readClass (n : ℕ) : classAt n ≫ readClass n = readMap := by
  simp only [classAt, readClass, Category.assoc, Iso.hom_inv_id_assoc, Iso.inv_hom_id_assoc]

example : (readClass 0).hom ((classAt 0).hom (tensorUnit 0)) = 1 := by
  change (classAt 0 ≫ readClass 0).hom (tensorUnit 0) = 1
  rw [classAt_readClass]
  exact tensorUnit_read 0

example : (classAt 0).hom (tensorUnit 0) ≠ 0 := by
  intro h
  have hv := congrArg (readClass 0).hom h
  change (classAt 0 ≫ readClass 0).hom (tensorUnit 0) = _ at hv
  rw [classAt_readClass, map_zero] at hv
  have : (1 : ZMod 3) = 0 := (tensorUnit_read 0).symm.trans hv
  norm_num at this

private theorem SBI_B_class_read : classAt 0 ≫ D.I 0 ≫ D.B 0 ≫ readClass 1 = L.B 0 ≫ readMap := by
  have h₀ : L.underlying.iCycles 0 ≫ classAt 0 = L.underlying.homologyπ 0 := by
    simp only [classAt, Category.assoc, Iso.hom_inv_id_assoc]
  have h₁ : L.underlying.homologyπ 1 ≫ readClass 1 = L.underlying.iCycles 1 ≫ readMap := by
    simp only [readClass, Category.assoc, Iso.hom_inv_id_assoc]
  apply (cancel_epi (L.underlying.iCycles 0)).1
  calc
    _ = (L.underlying.iCycles 0 ≫ classAt 0) ≫ D.I 0 ≫ D.B 0 ≫ readClass 1 := by
      simp only [Category.assoc]
    _ = (L.underlying.homologyπ 0 ≫ D.I 0 ≫ D.B 0) ≫ readClass 1 := by
      rw [h₀]; simp only [Category.assoc]
    _ = (L.cyclesB 0 ≫ L.underlying.homologyπ 1) ≫ readClass 1 := by
      rw [MixedComplex.coefficientSBIFunctor_I_B_on_cycles]
    _ = L.cyclesB 0 ≫ L.underlying.iCycles 1 ≫ readMap := by
      rw [Category.assoc, h₁]
    _ = _ := by rw [L.cyclesB_iCycles]; simp only [Category.assoc]

example : (readClass 1).hom ((D.B 0).hom ((D.I 0).hom ((classAt 0).hom (tensorUnit 0)))) = 1 := by
  change (classAt 0 ≫ D.I 0 ≫ D.B 0 ≫ readClass 1).hom (tensorUnit 0) = 1
  rw [SBI_B_class_read]
  exact B_zero_value

example : D.Exact := MixedComplex.coefficientSBIFunctor_exact ℤ M K

private abbrev Mbig := ModuleCat.of ℤ (ULift.{1} (ZMod 3))
private abbrev Lbig := ((MixedComplex.coefficientFunctor ℤ).obj Mbig).obj K
private def bigUnit (n : ℕ) : Lbig.underlying.X n :=
  (ULift.up (1 : ZMod 3)) ⊗ₜ[ℤ] (1 : ℤ)
private abbrev readBig := TensorProduct.rid ℤ (ULift.{1} (ZMod 3))

example : (readBig (bigUnit 0)).down = 1 := by simp [bigUnit, readBig]

example : bigUnit 0 ≠ 0 := by
  intro h
  have hv := congrArg (fun x => (readBig x).down) h
  simp [bigUnit, readBig] at hv

example : (readBig ((Lbig.B 0).hom (bigUnit 0))).down = 1 := by
  rw [bigUnit, MixedComplex.coefficientFunctor_B_tmul]
  change (readBig ((ULift.up (1 : ZMod 3)) ⊗ₜ[ℤ] (1 : ℤ))).down = 1
  simp [readBig]

example : (readBig (((((ModuleCat.tensorBifunctorAt ℤ).obj Mbig).mapRescaledMixedComplexHom
    2 weighted).underlying.f 0).hom (bigUnit 0))).down = 2 := by
  rw [bigUnit, MixedComplex.coefficientFunctor_mapRescaledHom_f_tmul, weighted_zero]
  norm_num [readBig]

example : (((MixedComplex.coefficientAssociator ℤ Mbig V).hom.app K).underlying.f 0).hom
    (((ULift.up (1 : ZMod 3)) ⊗ₜ[ℤ] (1 : ℤ)) ⊗ₜ[ℤ] (1 : ℤ)) =
    (ULift.up (1 : ZMod 3)) ⊗ₜ[ℤ] ((1 : ℤ) ⊗ₜ[ℤ] (1 : ℤ)) :=
  MixedComplex.coefficientAssociator_hom_f_tmul ℤ Mbig V K 0 _ _ _

end MathlibExtTest.MixedCoefficientWeights
