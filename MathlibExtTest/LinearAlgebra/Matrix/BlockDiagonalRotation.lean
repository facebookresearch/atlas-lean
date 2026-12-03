/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import MathlibExt.LinearAlgebra.Matrix.BlockDiagonalRotation

open Matrix MetaMathlibExt.Matrix Real

private noncomputable def twoBlocks (t : ℝ) : Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) ℝ :=
  blockDiagonal fun j : Fin 2 ↦ planarRotation (t * ![π / 2, 0] j)

private theorem planar_zero : planarRotation 0 = 1 := by
  obtain ⟨_, _, _, ho, _, _, hr, _, _⟩ := planarRotation_identities 0 0 0
  rw [sub_zero] at hr
  exact hr.symm.trans ho

-- The second coordinate, not the first, determines whether an entry is outside a block.
example : twoBlocks 1 (0, 0) (0, 1) = 0 :=
  blockDiagonal_apply_ne _ _ _ (by decide)

-- At position 1, the transpose of the block-diagonal matrix times the matrix itself
-- is the 4 × 4 identity.
example : (twoBlocks 1)ᵀ * twoBlocks 1 = 1 := by
  rw [twoBlocks, blockDiagonal_transpose, ← blockDiagonal_mul,
    ← blockDiagonal_one (o := Fin 2) (m := Fin 2) (α := ℝ)]
  apply congrArg blockDiagonal
  funext j
  exact (planarRotation_identities 0 0 (1 * ![π / 2, 0] j)).2.2.2.1

-- The minimum number of blocks is one; at position zero even a nonzero angle gives identity.
example : blockDiagonal (fun _ : Fin 1 ↦ planarRotation (0 * (π / 2))) = 1 := by
  rw [zero_mul, planar_zero]
  exact blockDiagonal_one

-- Read the lower-left entry of the positive quarter turn from its action on the first unit vector.
private theorem quarter_turn_lower_left : planarRotation (π / 2) 1 0 = 1 := by
  obtain ⟨_, _, _, _, _, _, _, ha, _⟩ := planarRotation_identities 0 0 (π / 2)
  simpa [Complex.orthonormalBasisOneI_repr_symm_apply, Matrix.toLpLin_apply, Matrix.mulVec,
    dotProduct, Fin.sum_univ_two, Complex.exp_ofReal_mul_I, Complex.mul_im] using
      congrArg Complex.im (ha (WithLp.toLp 2 ![1, 0]))

-- At positions 1 and 0 the first block of the product turns backwards, so its upper-right
-- entry is +1. The other block stays the identity and off-block entries are zero.
example : ((twoBlocks 1)ᵀ * twoBlocks 0) (0, 0) (1, 0) = 1 ∧
    ((twoBlocks 1)ᵀ * twoBlocks 0) (0, 1) (0, 1) = 1 ∧
    ((twoBlocks 1)ᵀ * twoBlocks 0) (0, 0) (1, 1) = 0 := by
  have hzero : twoBlocks 0 = 1 := by
    simp only [twoBlocks, zero_mul, planar_zero]
    exact blockDiagonal_one
  rw [hzero, mul_one]
  simp [twoBlocks, Matrix.transpose_apply, Matrix.blockDiagonal_apply, planar_zero,
    quarter_turn_lower_left]

-- A client can move a position of -1 to the other factor as a positive relative shift.
example : (twoBlocks (-1))ᵀ * twoBlocks 0 = twoBlocks 1 := by
  simpa only [twoBlocks, zero_sub, neg_neg] using
    (blockDiagonal_planarRotation_identities (by decide : 1 ≤ 2) ![π / 2, 0] (-1) 0).2
