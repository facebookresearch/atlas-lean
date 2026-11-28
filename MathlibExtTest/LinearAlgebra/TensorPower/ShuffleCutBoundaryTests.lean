/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.LinearAlgebra.TensorPower.ShuffleCutDescents
import MathlibExt.GroupTheory.Perm.OrderedDeletion
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.NormNum
import Mathlib.Data.Fin.VecNotation

/-!
# Compatible cuts and signed two-cut convolution

The permutation (1,3,0,2) has the unique compatible cut two; its inverse has two
separated descents and no compatible cut. On two distinct coordinate vectors, the
actual cut-shuffle convolution has identity and transposition coefficients three and minus one.
-/

noncomputable section

namespace ShuffleCutBoundaryTests

open Equiv.Perm
open scoped TensorProduct BigOperators

private def σ : Equiv.Perm (Fin 4) where
  toFun := ![1, 3, 0, 2]
  invFun := ![2, 0, 3, 1]
  left_inv := by decide
  right_inv := by decide

private theorem descents :
    descentPositions σ = {1} ∧ descentPositions σ.symm = {0, 2} := by
  constructor <;> unfold descentPositions <;> decide

private theorem boundary : descentBoundaries σ = {2} := by
  rw [descentBoundaries, descents.1]
  simp

example : ∀ c : TensorPower.CompatibleTwoCuts σ, c.val = 2 := by
  intro c
  have hm : (2 : Fin 5) ∈ descentBoundaries σ := by
    rw [boundary]
    simp
  exact (Finset.mem_singleton.mp (c.property hm)).symm

example : Fintype.card (TensorPower.CompatibleTwoCuts σ) = 1 ∧
    Fintype.card (TensorPower.CompatibleTwoCuts σ.symm) = 0 := by
  have hd : descentNumber σ = 1 := by simp [descentNumber, descents.1]
  have hi : descentNumber σ.symm = 2 := by simp [descentNumber, descents.2]
  constructor <;> rw [TensorPower.card_compatibleTwoCuts] <;> norm_num [hd, hi]

private def fixture :
    Σ z : TensorPower.ShuffleDegreeCut 4,
      AlgebraicTopology.EilenbergZilber.Shuffle z.1.1 z.1.2 :=
  ⟨⟨(2, 2), rfl⟩, ⟨σ, (TensorPower.isShuffle_iff_descentBoundaries_subset 2 2 σ).2
    (by rw [boundary]; exact le_refl _)⟩⟩

example : (TensorPower.shuffleCutPermutationEquiv 4 fixture).1 = σ ∧
    (TensorPower.shuffleCutPermutationEquiv 4 fixture).2.val = 2 := by
  constructor
  · exact (TensorPower.shuffleCutPermutationEquiv_perm fixture).trans (by
      apply Equiv.ext
      intro i
      rfl)
  · rfl

private abbrev V := Fin 2 → ℤ
private def e (i : Fin 2) : V := Pi.single i 1
private def read (p : Fin 2 → Fin 2) : TensorPower ℤ 2 V →ₗ[ℤ] ℤ :=
  PiTensorProduct.lift
    ((MultilinearMap.mkPiAlgebra ℤ (Fin 2) ℤ).compLinearMap
      (fun i => (LinearMap.proj (p i) : V →ₗ[ℤ] ℤ)))

private theorem read_tprod (p : Fin 2 → Fin 2) (a : Fin 2 → V) :
    read p (PiTensorProduct.tprod ℤ a) = ∏ i, a i (p i) := by
  rw [read, PiTensorProduct.lift.tprod]
  rfl

private theorem convolution_two :
    TensorPower.shuffleConvolutionTwo (k := ℤ) (V := V) 2 =
      3 • (LinearMap.id : Module.End ℤ (TensorPower ℤ 2 V)) -
        (PiTensorProduct.reindex ℤ (fun _ : Fin 2 => V)
          (Equiv.swap (0 : Fin 2) 1)).toLinearMap := by
  classical
  have hr :
      (PiTensorProduct.reindex ℤ (fun _ : Fin 2 => V)
        (1 : Equiv.Perm (Fin 2))).toLinearMap =
          (LinearMap.id : Module.End ℤ (TensorPower ℤ 2 V)) := by
    change (PiTensorProduct.reindex ℤ (fun _ : Fin 2 => V)
      (Equiv.refl (Fin 2))).toLinearMap = _
    rw [PiTensorProduct.reindex_refl]
    rfl
  have h0 : orderedFirst (0 : Fin 2) (1 : Equiv.Perm (Fin 1)) = 1 := by
    apply Equiv.ext
    intro i
    fin_cases i
    · exact orderedFirst_zero _ _
    · simpa using orderedFirst_succ (0 : Fin 2) (1 : Equiv.Perm (Fin 1)) (0 : Fin 1)
  have h1 : orderedFirst (1 : Fin 2) (1 : Equiv.Perm (Fin 1)) =
      Equiv.swap (0 : Fin 2) 1 := by
    apply Equiv.ext
    intro i
    fin_cases i
    · exact orderedFirst_zero _ _
    · simpa using orderedFirst_succ (1 : Fin 2) (1 : Equiv.Perm (Fin 1)) (0 : Fin 1)
  have hd : descentNumber (Equiv.swap (0 : Fin 2) 1) = 1 := by
    have hp : descentPositions (Equiv.swap (0 : Fin 2) 1) = {0} := by
      unfold descentPositions
      decide
    simp [descentNumber, hp]
  have hz : descentNumber (1 : Equiv.Perm (Fin 2)) = 0 :=
    (descentNumber_eq_zero_iff _).2 rfl
  letI : Subsingleton (Equiv.Perm (Fin 1)) :=
    ⟨fun a b => Equiv.ext (fun i => (Fin.eq_zero _).trans (Fin.eq_zero _).symm)⟩
  rw [TensorPower.shuffleConvolutionTwo_eq_descent_sum, sum_orderedFirst 1]
  simp_rw [Fintype.sum_subsingleton _ (1 : Equiv.Perm (Fin 1))]
  rw [Fin.sum_univ_two, h0, h1, hz, hd]
  norm_num [hr, sub_eq_add_neg]

example : read ![0, 1] (TensorPower.shuffleConvolutionTwo (k := ℤ) (V := V) 2
    (PiTensorProduct.tprod ℤ ![e 0, e 1])) = 3 ∧
    read ![1, 0] (TensorPower.shuffleConvolutionTwo (k := ℤ) (V := V) 2
      (PiTensorProduct.tprod ℤ ![e 0, e 1])) = -1 := by
  rw [convolution_two]
  constructor <;>
    norm_num [LinearMap.sub_apply, LinearMap.smul_apply, LinearMap.id_apply,
      PiTensorProduct.reindex_tprod, read_tprod, e, Pi.single_apply, Fin.prod_univ_succ,
      Equiv.swap_apply_def]

end ShuffleCutBoundaryTests
