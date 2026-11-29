/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

/- Author: @toskua -/

module

public import MathlibExt.Algebra.Homology.Hochschild.NonUnital.UnitizationNaturality
public import MathlibExt.Algebra.Homology.Hochschild.NonUnital.UnitizationScalarSource
public import MathlibExt.LinearAlgebra.Matrix.ZeroExtension.Trace
public import Mathlib.Algebra.Algebra.Bilinear
public import Mathlib.Data.Matrix.Basis
public meta import Mathlib.Tactic.NormNum

/-!
# Matrix words distinguish the two unitization coordinates

E01⊗E10 gives an ideal-leading normalized word detected with value 1. The external-unit-leading
word on E01 is detected by augmentation times its quotient coordinate, also with value 1.
The crossed detectors vanish. Top-left extension from size 2 to size 3 is genuinely nonunital,
while its unitization map retains the scalar 3 and transports the two word constructions.
No normalized-homology or comparison outcome is assumed.
-/

@[expose] public section
noncomputable section

open CategoryTheory CategoryTheory.Limits
open ModuleCat.Algebra.Hochschild ModuleCat.Algebra.Hochschild.NonUnital
open scoped TensorProduct

namespace MathlibExtTest.HochschildUnitizationMatrixWords

private abbrev A := Matrix (Fin 2) (Fin 2) ℚ
private abbrev B := Matrix (Fin 3) (Fin 3) ℚ
private abbrev U := Unitization ℚ A
private abbrev Q := quotientCarrier ℚ U
private abbrev x : A := Matrix.single 0 1 (1 : ℚ)
private abbrev y : A := Matrix.single 1 0 (1 : ℚ)
private abbrev raw1 : NonUnital.chainLevel ℚ A A 1 :=
  x ⊗ₜ[ℚ] PiTensorProduct.tprod ℚ (fun _ : Fin 1 => y)
private abbrev raw0 : NonUnital.chainLevel ℚ A A 0 :=
  x ⊗ₜ[ℚ] PiTensorProduct.tprod ℚ (fun i : Fin 0 => Fin.elim0 i)
private def evenWord := (unitizationEvenWord ℚ A 1).hom raw1
private def oddWord := (unitizationOddWord ℚ A 0).hom raw0
private def entry (i j : Fin 2) : A →ₗ[ℚ] ℚ :=
  (LinearMap.proj j).comp (LinearMap.proj i)
private abbrev oneFactor : TensorPower ℚ 1 Q ≃ₗ[ℚ] Q :=
  PiTensorProduct.subsingletonEquiv (R := ℚ) (s := fun _ : Fin 1 => Q) 0
private def tailEntry (i j : Fin 2) : TensorPower ℚ 1 Q →ₗ[ℚ] ℚ :=
  (entry i j).comp ((unitizationQuotientToOriginal ℚ A).comp oneFactor.toLinearMap)
private def evenRead : (normalizedBComplex ℚ U).X 1 →ₗ[ℚ] ℚ :=
  (LinearMap.mul' ℚ ℚ).comp
    (TensorProduct.map ((entry 0 1).comp (Unitization.sndHom ℚ ℚ A)) (tailEntry 1 0))
private def oddRead : (normalizedBComplex ℚ U).X 1 →ₗ[ℚ] ℚ :=
  (LinearMap.mul' ℚ ℚ).comp
    (TensorProduct.map (Unitization.fstHom ℚ A).toLinearMap (tailEntry 0 1))

private theorem tail_value (a : A) (i j : Fin 2) :
    tailEntry i j (PiTensorProduct.tprod ℚ
      (fun _ : Fin 1 => originalToUnitizationQuotient ℚ A a)) = a i j := by
  change entry i j (unitizationQuotientToOriginal ℚ A
    (oneFactor (PiTensorProduct.tprod ℚ
      (fun _ : Fin 1 => originalToUnitizationQuotient ℚ A a)))) = _
  rw [PiTensorProduct.subsingletonEquiv_apply_tprod]
  change entry i j (unitizationQuotientToOriginal ℚ A
    ((unitSubmodule ℚ U).mkQ (Unitization.inr a))) = a i j
  rw [unitizationQuotientToOriginal_mkQ]
  rfl

private theorem even_value : evenRead evenWord = 1 := by
  rw [evenWord, unitizationEvenWord_tprod]
  change LinearMap.mul' ℚ ℚ (TensorProduct.map
    ((entry 0 1).comp (Unitization.sndHom ℚ ℚ A)) (tailEntry 1 0)
    (Unitization.inr x ⊗ₜ[ℚ] PiTensorProduct.tprod ℚ
      (fun _ : Fin 1 => originalToUnitizationQuotient ℚ A y))) = 1
  rw [TensorProduct.map_tmul, LinearMap.mul'_apply, tail_value]
  norm_num [entry, x, y, Matrix.single_apply]
private theorem odd_value : oddRead oddWord = 1 := by
  rw [oddWord, unitizationOddWord_tprod]
  have ht : (fun i : Fin 1 => originalToUnitizationQuotient ℚ A
      ((Fin.cons x (fun i : Fin 0 => Fin.elim0 i)) i)) =
      (fun _ : Fin 1 => originalToUnitizationQuotient ℚ A x) := by
    funext i
    have hi : i = 0 := Subsingleton.elim _ _
    subst i
    rfl
  rw [ht]
  change LinearMap.mul' ℚ ℚ (TensorProduct.map (Unitization.fstHom ℚ A).toLinearMap
    (tailEntry 0 1) ((1 : U) ⊗ₜ[ℚ] PiTensorProduct.tprod ℚ
      (fun _ : Fin 1 => originalToUnitizationQuotient ℚ A x))) = 1
  rw [TensorProduct.map_tmul, LinearMap.mul'_apply, tail_value]
  norm_num [x, Matrix.single_apply]

example : evenRead evenWord = 1 := even_value
example : oddRead oddWord = 1 := odd_value
example : evenWord ≠ 0 := by
  intro h
  have hz : evenRead evenWord = 0 := (congrArg evenRead h).trans evenRead.map_zero
  have : (1 : ℚ) = 0 := even_value.symm.trans hz
  norm_num at this
example : oddWord ≠ 0 := by
  intro h
  have hz : oddRead oddWord = 0 := (congrArg oddRead h).trans oddRead.map_zero
  have : (1 : ℚ) = 0 := odd_value.symm.trans hz
  norm_num at this
example : oddRead evenWord = 0 := by
  rw [evenWord, unitizationEvenWord_tprod]
  change LinearMap.mul' ℚ ℚ (TensorProduct.map (Unitization.fstHom ℚ A).toLinearMap
    (tailEntry 0 1) (Unitization.inr x ⊗ₜ[ℚ] PiTensorProduct.tprod ℚ
      (fun _ : Fin 1 => originalToUnitizationQuotient ℚ A y))) = 0
  rw [TensorProduct.map_tmul, LinearMap.mul'_apply, tail_value]
  simp

private def f : A →ₙₐ[ℚ] B :=
  Matrix.zeroExtendAlgHom (k := ℚ) (A := ℚ) (show 2 ≤ 3 by decide)
example : f 1 ≠ (1 : B) := by
  intro h
  have hv := congrArg (fun m : B => m 2 2) h
  norm_num [f, Matrix.zeroExtendAlgHom_apply, Matrix.zeroExtend_apply] at hv
example : (unitizationMap ℚ A f (Unitization.inl (3 : ℚ) + Unitization.inr x)).fst = 3 := by
  rw [map_add, unitizationMap_inl, unitizationMap_inr]
  rfl
example : (unitizationMap ℚ A f (Unitization.inl (3 : ℚ) + Unitization.inr x)).snd 0 1 = 1 := by
  rw [map_add, unitizationMap_inl, unitizationMap_inr]
  norm_num [f, x, Matrix.zeroExtendAlgHom_apply, Matrix.zeroExtend_apply, Matrix.single_apply]

example : unitizationNormalizedLevelMap f 1 evenWord = (unitizationEvenWord ℚ B 1).hom
    (f x ⊗ₜ[ℚ] PiTensorProduct.tprod ℚ (fun _ : Fin 1 => f y)) := by
  have h := congrArg (fun g => g raw1) (unitizationEvenWord_naturality f 1)
  simpa only [LinearMap.comp_apply, TensorPower.consLevelMap, TensorProduct.map_tmul,
    PiTensorProduct.map_tprod] using h
example : unitizationNormalizedLevelMap f 1 oddWord = (unitizationOddWord ℚ B 0).hom
    (f x ⊗ₜ[ℚ] PiTensorProduct.tprod ℚ (fun i : Fin 0 => Fin.elim0 i)) := by
  have h := congrArg (fun g => g raw0) (unitizationOddWord_naturality f 0)
  simpa only [LinearMap.comp_apply, TensorPower.consLevelMap, TensorProduct.map_tmul,
    PiTensorProduct.map_tprod] using h

end MathlibExtTest.HochschildUnitizationMatrixWords
