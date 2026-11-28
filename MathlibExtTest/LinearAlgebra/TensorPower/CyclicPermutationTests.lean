/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.LinearAlgebra.TensorPower.Cyclic
import MathlibExt.LinearAlgebra.TensorPower.PermutationOperators
import MathlibExt.LinearAlgebra.TensorPower.Snoc
import MathlibExt.Combinatorics.Perm.CyclicNormElement
import Mathlib.LinearAlgebra.Multilinear.Basic
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.FinCases

/-!
# Signed tensor rotations on distinct vectors

Integer coordinate vectors on ULift Fin 4 have a carrier universe larger than the ring.
Native multilinear coordinate evaluations distinguish rotation directions and signs, read
weighted coefficient permutations, and detect a nonzero alternating two-factor norm.
-/

noncomputable section

namespace CyclicPermutationTests

open scoped TensorProduct BigOperators

private abbrev V := ULift.{1} (Fin 4) → ℤ
private def e (i : Fin 4) : V := Pi.single (ULift.up i) 1

private def read (n : ℕ) (p : Fin n → Fin 4) : TensorPower ℤ n V →ₗ[ℤ] ℤ :=
  PiTensorProduct.lift
    ((MultilinearMap.mkPiAlgebra ℤ (Fin n) ℤ).compLinearMap
      (fun i => (LinearMap.proj (ULift.up (p i)) : V →ₗ[ℤ] ℤ)))

private theorem read_tprod (n : ℕ) (p : Fin n → Fin 4) (a : Fin n → V) :
    read n p (PiTensorProduct.tprod ℤ a) = ∏ i, a i (ULift.up (p i)) := by
  rw [read, PiTensorProduct.lift.tprod]
  rfl

example : read 4 ![3, 0, 1, 2] (TensorPower.rotation ℤ V 3
    (PiTensorProduct.tprod ℤ e)) = 1 ∧
    read 4 ![3, 0, 1, 2] (TensorPower.cyclicOperator ℤ V 3
      (PiTensorProduct.tprod ℤ e)) = -1 := by
  constructor
  · rw [TensorPower.rotation_tprod, read_tprod]
    norm_num [e, Pi.single_apply, Fin.prod_univ_succ, finRotate_symm_apply]
  · rw [TensorPower.cyclicOperator_tprod, map_smul, read_tprod]
    norm_num [e, Pi.single_apply, Fin.prod_univ_succ, finRotate_symm_apply]

example : read 4 ![1, 2, 3, 0] (TensorPower.cyclicRepresentation ℤ V 3
    (Multiplicative.ofAdd ((-(1 : ℤ)) : ZMod 4)) (PiTensorProduct.tprod ℤ e)) = -1 ∧
    read 4 ![3, 0, 1, 2] (TensorPower.cyclicRepresentation ℤ V 3
      (Multiplicative.ofAdd ((-(1 : ℤ)) : ZMod 4)) (PiTensorProduct.tprod ℤ e)) = 0 := by
  constructor <;>
    rw [TensorPower.cyclicRepresentation_inverse_natCast_tprod ℤ V 3 1 e,
      map_smul, read_tprod] <;>
    norm_num [e, Pi.single_apply, Fin.prod_univ_succ, finRotate_apply]

example : TensorPower.cyclicOperator ℤ V 0 = 1 ∧ TensorPower.norm ℤ V 0 = 1 ∧
    TensorPower.consCyclicOperator ℤ V 0 = 1 ∧ TensorPower.consNorm ℤ V 0 = 1 := by
  simp

private theorem norm_two :
    TensorPower.norm ℤ V 1 (PiTensorProduct.tprod ℤ ![e 0, e 1]) =
      PiTensorProduct.tprod ℤ ![e 0, e 1] - PiTensorProduct.tprod ℤ ![e 1, e 0] := by
  rw [TensorPower.norm_apply]
  simp only [Finset.sum_range_succ, Finset.sum_range_zero, pow_zero, pow_one, zero_add]
  change PiTensorProduct.tprod ℤ ![e 0, e 1] +
    TensorPower.cyclicOperator ℤ V 1 (PiTensorProduct.tprod ℤ ![e 0, e 1]) = _
  rw [TensorPower.cyclicOperator_tprod]
  have h : (fun i : Fin 2 => (![e 0, e 1] : Fin 2 → V) ((finRotate 2).symm i)) =
      ![e 1, e 0] := by
    funext i
    fin_cases i <;> simp [finRotate_symm_apply]
  rw [h]
  simp [sub_eq_add_neg]

example : read 2 ![0, 1] (TensorPower.norm ℤ V 1
    (PiTensorProduct.tprod ℤ ![e 0, e 1])) = 1 ∧
    read 2 ![1, 0] (TensorPower.norm ℤ V 1
      (PiTensorProduct.tprod ℤ ![e 0, e 1])) = -1 := by
  rw [norm_two]
  constructor <;> norm_num [map_sub, read_tprod, e, Pi.single_apply, Fin.prod_univ_succ]

private def weight (σ : Equiv.Perm (Fin 2)) : ℤ :=
  if σ = Equiv.swap (0 : Fin 2) 1 then 2 else 0

example : read 2 ![1, 0] (TensorProduct.lid ℤ (TensorPower ℤ 2 V)
    (TensorPower.coefficientPermutationOperator (k := ℤ) (M := ℤ) (V := V) 2 weight
      (5 ⊗ₜ[ℤ] PiTensorProduct.tprod ℤ ![e 0, e 1]))) = 10 := by
  classical
  rw [TensorPower.coefficientPermutationOperator, TensorProduct.map_tmul,
    LinearMap.id_apply, TensorProduct.lid_tmul, map_smul,
    TensorPower.permutationOperator_tprod]
  simp only [weight, ite_smul, zero_smul, Finset.sum_ite_eq',
    Finset.mem_univ, ite_true]
  rw [map_smul, read_tprod]
  norm_num [e, Pi.single_apply, Fin.prod_univ_succ, Equiv.swap_apply_def]

example : read 4 ![0, 1, 2, 3] (TensorPower.snocEquiv ℤ V 3
    (PiTensorProduct.tprod ℤ ![e 0, e 1, e 2] ⊗ₜ[ℤ] e 3)) = 1 := by
  rw [TensorPower.snocEquiv_tmul, read_tprod]
  norm_num [e, Pi.single_apply, Fin.snoc, Fin.prod_univ_succ]

example : read 2 ![1, 0] (TensorPower.consEquiv ℤ V 1
    (TensorPower.consNorm ℤ V 1 ((TensorPower.consEquiv ℤ V 1).symm
      (PiTensorProduct.tprod ℤ ![e 0, e 1])))) = -1 := by
  rw [TensorPower.consNorm_coordinates, LinearEquiv.apply_symm_apply, norm_two]
  norm_num [map_sub, read_tprod, e, Pi.single_apply, Fin.prod_univ_succ]

example : (Equiv.Perm.signedCyclicNormElement ℤ 1).coeff 1 = 1 ∧
    (Equiv.Perm.signedCyclicNormElement ℤ 1).coeff (finRotate 2) = -1 := by
  constructor <;>
    rw [Equiv.Perm.signedCyclicNormElement, Fin.sum_univ_two] <;>
    norm_num [Equiv.Perm.sign_finRotate, Finsupp.single_apply]

end CyclicPermutationTests
