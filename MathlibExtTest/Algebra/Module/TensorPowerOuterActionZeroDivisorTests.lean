/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Algebra.Module.TensorPowerOuterAction
import Mathlib.LinearAlgebra.Matrix.StdBasis
import Mathlib.LinearAlgebra.Matrix.Notation
import Mathlib.LinearAlgebra.PiTensorProduct.Basic
import Mathlib.Data.ZMod.Basic
import Mathlib.Tactic.FinCases

/-!
# Noncommutative outer tensor action on matrix units

In Mat₂(ℤ/6), the scalar E₀₁ ⊗ op(E₁₀) acts on the tensor E₁₀ ⊗ E₀₁.
Independent entry detectors read the input and the resulting nonzero tensor.
Reversing the final multiplication gives a tensor whose output detector is zero.
-/

noncomputable section
open scoped TensorProduct

namespace MathlibExtTest.TensorPowerOuterAction

private abbrev k := ZMod 6
private abbrev A := Matrix (Fin 2) (Fin 2) k
private abbrev W := A ⊗[k] TensorPower k 1 A
private def x : A := !![0, 1; 0, 0]
private def y : A := !![0, 0; 1, 0]
private def p : A := !![1, 0; 0, 0]
private def q : A := !![0, 0; 0, 1]

private def entry (i j : Fin 2) : A →ₗ[k] k where
  toFun a := a i j
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

private def read (i j r s : Fin 2) : W →ₗ[k] k :=
  TensorProduct.lift ((entry i j).smulRight
    (PiTensorProduct.lift ((MultilinearMap.mkPiRing k (Fin 1) (1 : k)).compLinearMap
      (fun _ : Fin 1 => entry r s))))

private lemma read_tprod (i j r s : Fin 2) (a : A) (v : Fin 1 → A) :
    read i j r s (a ⊗ₜ[k] PiTensorProduct.tprod k v) = a i j * (v 0) r s := by
  change (a i j) •
    (PiTensorProduct.lift
      ((MultilinearMap.mkPiRing k (Fin 1) (1 : k)).compLinearMap
        (fun _ : Fin 1 => entry r s)) (PiTensorProduct.tprod k v)) = _
  rw [PiTensorProduct.lift.tprod, MultilinearMap.compLinearMap_apply,
    MultilinearMap.mkPiRing_apply, Fin.prod_univ_one]
  change (a i j) * ((v 0) r s * (1 : k)) = (a i j) * (v 0) r s
  rw [mul_one]

private lemma xy : x * y = p := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [x, y, p, Matrix.mul_apply, Fin.sum_univ_two]

private lemma yx : y * x = q := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [x, y, q, Matrix.mul_apply, Fin.sum_univ_two]

private def vector : W := y ⊗ₜ[k] PiTensorProduct.tprod k (fun _ : Fin 1 => x)
private def reversedRight : W :=
  (x * y) ⊗ₜ[k] PiTensorProduct.tprod k (fun _ : Fin 1 => y * x)

private lemma read_vector : read 1 0 0 1 vector = 1 := by
  simp [vector, read_tprod, x, y]

private lemma read_reversedRight : read 0 0 0 0 reversedRight = 0 := by
  simp [reversedRight, read_tprod, xy, yx, p, q]

private def acted : W :=
  letI := TensorPower.outerModule k A 0
  (x ⊗ₜ[k] MulOpposite.op y) • vector

private lemma read_acted : read 0 0 0 0 acted = 1 := by
  letI := TensorPower.outerModule k A 0
  change read 0 0 0 0
    ((x ⊗ₜ[k] MulOpposite.op y) • (y ⊗ₜ[k] PiTensorProduct.tprod k
      (fun _ : Fin 1 => x))) = 1
  calc
    read 0 0 0 0
        ((x ⊗ₜ[k] MulOpposite.op y) • (y ⊗ₜ[k] PiTensorProduct.tprod k
          (fun _ : Fin 1 => x))) =
        read 0 0 0 0 ((x * y) ⊗ₜ[k] PiTensorProduct.tprod k
          (Fin.snoc (Fin.init (fun _ : Fin 1 => x)) (x * y))) :=
      congrArg (read 0 0 0 0)
        (TensorPower.outerModule_tprod k A 0 x y y (fun _ : Fin 1 => x))
    _ = (x * y) 0 0 *
        (Fin.snoc (Fin.init (fun _ : Fin 1 => x)) (x * y) (Fin.last 0)) 0 0 :=
      read_tprod 0 0 0 0 (x * y)
        (Fin.snoc (Fin.init (fun _ : Fin 1 => x)) (x * y))
    _ = (x * y) 0 0 * (x * y) 0 0 := by rw [Fin.snoc_last]
    _ = p 0 0 * p 0 0 := congrArg (fun z : A => z 0 0 * z 0 0) xy
    _ = 1 := by
      change (1 : k) * (1 : k) = 1
      exact one_mul (1 : k)

private lemma nonzero_of_read_one (ρ : W →ₗ[k] k) (v : W) (h : ρ v = 1) : v ≠ 0 := by
  intro hv
  have hz := congrArg ρ hv
  rw [h, map_zero] at hz
  exact (by decide : (1 : k) ≠ 0) hz

example : read 1 0 0 1 vector = 1 ∧ vector ≠ 0 ∧
    read 0 0 0 0 acted = 1 ∧ acted ≠ 0 := by
  exact ⟨read_vector, nonzero_of_read_one _ _ read_vector,
    read_acted, nonzero_of_read_one _ _ read_acted⟩

example : read 0 0 0 0 reversedRight = 0 ∧ acted ≠ reversedRight := by
  refine ⟨read_reversedRight, ?_⟩
  intro h
  have hr := congrArg (read 0 0 0 0) h
  rw [read_acted, read_reversedRight] at hr
  exact (by decide : (1 : k) ≠ 0) hr

end MathlibExtTest.TensorPowerOuterAction
