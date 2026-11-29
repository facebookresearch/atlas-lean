/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Algebra.Module.TensorPowerOuterAction
import Mathlib.Data.Matrix.Basic
import Mathlib.LinearAlgebra.Multilinear.Basic
import Mathlib.LinearAlgebra.PiTensorProduct.Basic
import Mathlib.Tactic.FinCases

/-!
# Noncommutative outer actions on integer tensor words

The coefficient algebra is the ring of two-by-two integer matrices. The acting left matrix
E₀₁ and first factor E₁₀ multiply to E₀₀, while reversing their order gives E₁₁. Likewise the
last factor E₀₁ multiplied on the right by E₁₀ gives E₀₀, with the reversed order giving E₁₁.

A lifted multilinear entry detector has value one on the actual outer action and zero on
either reversed order or on an action incorrectly applied to the middle factor. The
one-factor case also remains nonzero when the middle tensor word is empty.
-/

set_option autoImplicit false

noncomputable section

open scoped TensorProduct
open MulOpposite

namespace MathlibExtTest.Algebra.Module.TensorPowerOuterActionTests

private abbrev A := Matrix (Fin 2) (Fin 2) ℤ

private def matrixUnit (i j : Fin 2) : A :=
  fun r c => if r = i ∧ c = j then (1 : ℤ) else 0

private abbrev e00 := matrixUnit 0 0
private abbrev e01 := matrixUnit 0 1
private abbrev e10 := matrixUnit 1 0
private abbrev e11 := matrixUnit 1 1

private lemma e01_mul_e10 : e01 * e10 = e00 := by
  ext i j
  fin_cases i <;> fin_cases j <;> decide

private lemma e10_mul_e01 : e10 * e01 = e11 := by
  ext i j
  fin_cases i <;> fin_cases j <;> decide

private abbrev entry (i j : Fin 2) : A →ₗ[ℤ] ℤ :=
  (LinearMap.proj j : (Fin 2 → ℤ) →ₗ[ℤ] ℤ).comp
    (LinearMap.proj i : A →ₗ[ℤ] (Fin 2 → ℤ))

/-- A linear detector descended from actual entry-wise multilinear data. -/
private def detector (m : ℕ) (select : Fin m → A →ₗ[ℤ] ℤ) :
    A ⊗[ℤ] TensorPower ℤ m A →ₗ[ℤ] ℤ :=
  TensorProduct.lift ((entry 0 0).smulRight
    (PiTensorProduct.lift
      ((MultilinearMap.mkPiAlgebra ℤ (Fin m) ℤ).compLinearMap select)))

private lemma detector_tprod (m : ℕ) (select : Fin m → A →ₗ[ℤ] ℤ)
    (a₀ : A) (a : Fin m → A) :
    detector m select (a₀ ⊗ₜ[ℤ] PiTensorProduct.tprod ℤ a) =
      entry 0 0 a₀ * ∏ i, select i (a i) := by
  let L : TensorPower ℤ m A →ₗ[ℤ] ℤ :=
    PiTensorProduct.lift ((MultilinearMap.mkPiAlgebra ℤ (Fin m) ℤ).compLinearMap select)
  let b : A →ₗ[ℤ] TensorPower ℤ m A →ₗ[ℤ] ℤ := (entry 0 0).smulRight L
  have ht : detector m select (a₀ ⊗ₜ[ℤ] PiTensorProduct.tprod ℤ a) =
      b a₀ (PiTensorProduct.tprod ℤ a) := TensorProduct.lift.tmul (f' := b) a₀ _
  have hp : L (PiTensorProduct.tprod ℤ a) = ∏ i, select i (a i) :=
    PiTensorProduct.lift.tprod
      (φ := (MultilinearMap.mkPiAlgebra ℤ (Fin m) ℤ).compLinearMap select) a
  have hb : b a₀ (PiTensorProduct.tprod ℤ a) = entry 0 0 a₀ * L (PiTensorProduct.tprod ℤ a) := rfl
  exact ht.trans (hb.trans (congrArg (fun z : ℤ => entry 0 0 a₀ * z) hp))

private abbrev twoWord : Fin 2 → A := fun _ => e01
private abbrev oneWord : Fin 1 → A := fun _ => e01
private abbrev twoOutput : Fin 2 → A := Fin.snoc (Fin.init twoWord) e00
private abbrev oneOutput : Fin 1 → A := fun _ => e00

private abbrev selectTwo : Fin 2 → A →ₗ[ℤ] ℤ :=
  fun i => if i = 0 then entry 0 1 else entry 0 0

private abbrev selectOne : Fin 1 → A →ₗ[ℤ] ℤ := fun _ => entry 0 0
private abbrev detectTwo := detector 2 selectTwo
private abbrev detectOne := detector 1 selectOne
private abbrev X₂ := A ⊗[ℤ] TensorPower ℤ 2 A
private abbrev X₁ := A ⊗[ℤ] TensorPower ℤ 1 A

private def actedTwo : X₂ :=
  letI := TensorPower.outerModule ℤ A 1
  (e01 ⊗ₜ[ℤ] op e10) • (e10 ⊗ₜ[ℤ] PiTensorProduct.tprod ℤ twoWord)

private def actedOne : X₁ :=
  letI := TensorPower.outerModule ℤ A 0
  (e01 ⊗ₜ[ℤ] op e10) • (e10 ⊗ₜ[ℤ] PiTensorProduct.tprod ℤ oneWord)

private lemma actedTwo_eq : actedTwo = e00 ⊗ₜ[ℤ] PiTensorProduct.tprod ℤ twoOutput := by
  let := TensorPower.outerModule ℤ A 1
  have h := TensorPower.outerModule_tprod ℤ A 1 e01 e10 e10 twoWord
  exact h.trans (congrArg₂
    (fun x y : A => x ⊗ₜ[ℤ] PiTensorProduct.tprod ℤ (Fin.snoc (Fin.init twoWord) y))
    e01_mul_e10 e01_mul_e10)

private lemma actedOne_eq : actedOne = e00 ⊗ₜ[ℤ] PiTensorProduct.tprod ℤ oneOutput := by
  let := TensorPower.outerModule ℤ A 0
  have h := TensorPower.outerModule_tprod ℤ A 0 e01 e10 e10 oneWord
  have hf : Fin.snoc (Fin.init oneWord) e00 = oneOutput := by
    funext i
    fin_cases i
    rfl
  exact h.trans ((congrArg₂
    (fun x y : A => x ⊗ₜ[ℤ] PiTensorProduct.tprod ℤ (Fin.snoc (Fin.init oneWord) y))
    e01_mul_e10 e01_mul_e10).trans
      (congrArg (fun a : Fin 1 → A => e00 ⊗ₜ[ℤ] PiTensorProduct.tprod ℤ a) hf))

private lemma actedTwo_value : detectTwo actedTwo = (1 : ℤ) := by
  rw [actedTwo_eq, detector_tprod]
  decide

private lemma actedOne_value : detectOne actedOne = (1 : ℤ) := by
  rw [actedOne_eq, detector_tprod]
  decide

private def reversedLeft : X₂ :=
  (e10 * e01) ⊗ₜ[ℤ] PiTensorProduct.tprod ℤ twoOutput

private def reversedRight : X₂ :=
  e00 ⊗ₜ[ℤ] PiTensorProduct.tprod ℤ (Fin.snoc (Fin.init twoWord) (e10 * e01))

private def misplacedRight : X₂ :=
  e00 ⊗ₜ[ℤ] PiTensorProduct.tprod ℤ
    (fun i : Fin 2 => if i = 0 then e01 * e10 else e01)

private lemma reversedLeft_value : detectTwo reversedLeft = (0 : ℤ) := by
  rw [reversedLeft, detector_tprod]
  decide

private lemma reversedRight_value : detectTwo reversedRight = (0 : ℤ) := by
  rw [reversedRight, detector_tprod]
  decide

private lemma misplacedRight_value : detectTwo misplacedRight = (0 : ℤ) := by
  rw [misplacedRight, detector_tprod]
  decide

example : e01 * e10 = e00 ∧ e10 * e01 = e11 := ⟨e01_mul_e10, e10_mul_e01⟩

example : actedTwo = e00 ⊗ₜ[ℤ] PiTensorProduct.tprod ℤ twoOutput := actedTwo_eq

example : detectTwo actedTwo = (1 : ℤ) ∧ actedTwo ≠ 0 := by
  refine ⟨actedTwo_value, ?_⟩
  intro h
  have hbad : (1 : ℤ) = 0 := actedTwo_value.symm.trans
    ((congrArg detectTwo h).trans detectTwo.map_zero)
  exact one_ne_zero hbad

example : detectTwo reversedLeft = (0 : ℤ) ∧ actedTwo ≠ reversedLeft := by
  refine ⟨reversedLeft_value, ?_⟩
  intro h
  have hbad : (1 : ℤ) = 0 := actedTwo_value.symm.trans
    ((congrArg detectTwo h).trans reversedLeft_value)
  exact one_ne_zero hbad

example : detectTwo reversedRight = (0 : ℤ) ∧ actedTwo ≠ reversedRight := by
  refine ⟨reversedRight_value, ?_⟩
  intro h
  have hbad : (1 : ℤ) = 0 := actedTwo_value.symm.trans
    ((congrArg detectTwo h).trans reversedRight_value)
  exact one_ne_zero hbad

example : detectTwo misplacedRight = (0 : ℤ) ∧ actedTwo ≠ misplacedRight := by
  refine ⟨misplacedRight_value, ?_⟩
  intro h
  have hbad : (1 : ℤ) = 0 := actedTwo_value.symm.trans
    ((congrArg detectTwo h).trans misplacedRight_value)
  exact one_ne_zero hbad

example : detectOne actedOne = (1 : ℤ) ∧ actedOne ≠ 0 := by
  refine ⟨actedOne_value, ?_⟩
  intro h
  have hbad : (1 : ℤ) = 0 := actedOne_value.symm.trans
    ((congrArg detectOne h).trans detectOne.map_zero)
  exact one_ne_zero hbad

example :
    letI := TensorPower.outerModule ℤ A 1
    detectTwo (((2 : ℤ) • (e01 ⊗ₜ[ℤ] op e10)) •
      (e10 ⊗ₜ[ℤ] PiTensorProduct.tprod ℤ twoWord)) = (2 : ℤ) := by
  let := TensorPower.outerModule ℤ A 1
  let : IsScalarTower ℤ (A ⊗[ℤ] Aᵐᵒᵖ) X₂ := TensorPower.outerScalarTower ℤ A 1
  rw [smul_assoc]
  change detectTwo ((2 : ℤ) • actedTwo) = (2 : ℤ)
  rw [map_smul, actedTwo_value]
  rfl

end MathlibExtTest.Algebra.Module.TensorPowerOuterActionTests
