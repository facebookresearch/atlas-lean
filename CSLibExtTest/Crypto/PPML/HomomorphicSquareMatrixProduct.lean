/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import CSLibExt.Crypto.PPML.HomomorphicSquareMatrixProduct

/-!
# Integer examples for the permuted Hadamard product

Two nonsymmetric pairs of matrices exercise every slot of each permutation, including
wraparound. The ordinary products and shifted sums are checked against explicit answers,
without using the general multiplication identity as an oracle. The checks are named so
that their proofs are retained for kernel replay.
-/

@[expose] public section

namespace Cslib.Crypto.PPML.HomomorphicSquareMatrixProduct

private def a₂ : Matrix (Fin 2) (Fin 2) ℤ := !![1, 2; 3, 4]
private def b₂ : Matrix (Fin 2) (Fin 2) ℤ := !![4, 3; 2, 1]
private def c₂ : Matrix (Fin 2) (Fin 2) ℤ := !![8, 5; 20, 13]

private theorem sigma_two : sigmaPerm a₂ = !![1, 2; 4, 3] := by decide +kernel
private theorem tau_two : tauPerm b₂ = !![4, 1; 2, 3] := by decide +kernel
private theorem phi_two : phiShift a₂ = !![2, 1; 4, 3] := by decide +kernel
private theorem psi_two : psiShift b₂ = !![2, 1; 4, 3] := by decide +kernel

private theorem product_two : a₂ * b₂ = c₂ ∧ c₂ = ∑ k : Fin 2,
    (phiShift^[k.val] (sigmaPerm a₂)).hadamard (psiShift^[k.val] (tauPerm b₂)) := by
  decide +kernel

private def a₃ : Matrix (Fin 3) (Fin 3) ℤ := !![1, 2, 3; 4, 5, 6; 7, 8, 9]
private def b₃ : Matrix (Fin 3) (Fin 3) ℤ := !![9, 8, 7; 6, 5, 4; 3, 2, 1]
private def c₃ : Matrix (Fin 3) (Fin 3) ℤ := !![30, 24, 18; 84, 69, 54; 138, 114, 90]

private theorem sigma_three : sigmaPerm a₃ = !![1, 2, 3; 5, 6, 4; 9, 7, 8] := by decide +kernel
private theorem tau_three : tauPerm b₃ = !![9, 5, 1; 6, 2, 7; 3, 8, 4] := by decide +kernel
private theorem phi_three : phiShift a₃ = !![2, 3, 1; 5, 6, 4; 8, 9, 7] := by decide +kernel
private theorem psi_three : psiShift b₃ = !![6, 5, 4; 3, 2, 1; 9, 8, 7] := by decide +kernel

private theorem summand_three : summandBilinear 2 a₃ b₃ = !![9, 8, 8; 36, 25, 6; 48, 18, 49] := by
  decide +kernel

private theorem product_three : a₃ * b₃ = c₃ ∧ c₃ = ∑ k : Fin 3,
    (phiShift^[k.val] (sigmaPerm a₃)).hadamard (psiShift^[k.val] (tauPerm b₃)) := by
  decide +kernel

private theorem sigma_offsets : diagonalOffsets (sigmaIndex (d := 3)) = {0, 1, 2, 7, 8} := by
  decide +kernel
private theorem phi_offsets : diagonalOffsets (phiIndex (2 : Fin 3)) = {2, 8} := by decide +kernel
private theorem psi_offsets : diagonalOffsets (psiIndex (2 : Fin 3)) = {6} := by decide +kernel
private theorem tau_offsets : diagonalOffsets (tauIndex (d := 3)) = {0, 3, 6} := by decide +kernel
private theorem singleton_offsets : diagonalOffsets (sigmaIndex (d := 1)) = {0} := by decide +kernel

open scoped Fin.NatCast

-- An exact plaintext interpreter witnesses the gate laws without assuming any cryptosystem.
private def plain (d : ℕ) [NeZero d] : PackedOps d (Fin (d * d) → ℤ) where
  rotate a v s := v (s + (a : Fin _))
  mask m v s := if m s then v s else 0
  sum t f s := ∑ i ∈ t, f i s
  mul x y s := x s * y s

private theorem plain_decodes (d : ℕ) [NeZero d] : (plain d).Decodes id := by
  constructor <;> intros <;> rfl

private theorem packed_three : (plain 3).product (rowMajor a₃) (rowMajor b₃) = rowMajor c₃ := by
  decide +kernel
private theorem depth_one : (depthGates 1).product (0, 0) (0, 0) = (1, 1) := by decide +kernel
private theorem depth_three : (depthGates 3).product (0, 0) (0, 0) = (2, 1) := by decide +kernel

private theorem cost_two : (productSchedule (d := 2)).gateCount = 22 := by decide +kernel
private theorem cost_three : (productSchedule (d := 3)).gateCount = 39 := by decide +kernel

-- A redundant rotation of the whole output has a cost even though it rotates by zero.
private theorem extra_rotate : (Schedule.rotate 0 (productSchedule (d := 3))).gateCount = 40 := by
  decide +kernel

-- One additional multiplication of the computed product by the second input also costs one.
private theorem extra_mul :
    (Schedule.mul (productSchedule (d := 3)) .right).gateCount = 40 := by decide +kernel

-- The left wire is read twice, but the rotation producing it is paid for only once.
private theorem share_cost :
    (Schedule.share (.rotate 0 .left) .right (.mul .left .left) : Schedule 3).gateCount = 2 ∧
    (Schedule.mul (.rotate 0 .left) (.rotate 0 .left) : Schedule 3).gateCount = 3 := by
  decide +kernel

end Cslib.Crypto.PPML.HomomorphicSquareMatrixProduct
