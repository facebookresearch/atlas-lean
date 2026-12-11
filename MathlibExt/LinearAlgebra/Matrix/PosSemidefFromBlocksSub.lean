/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.LinearAlgebra.Matrix.PosDef
public import Mathlib.Analysis.Complex.Order

/-!
# Positive semidefinite block matrices and their off-diagonal parts

If the Hermitian block matrix `[[A, X], [Xᴴ, B]]` is positive semidefinite, then so is
`A + B - (X + Xᴴ)`: its quadratic form at `u` is the block form at `(u, -u)`.

## Main results

* `Matrix.PosSemidef.add_sub_add_conjTranspose_of_fromBlocks`
-/

@[expose] public section

open Matrix
open scoped ComplexOrder

namespace Matrix

/-- If `fromBlocks A X Xᴴ B` is positive semidefinite, then `A + B - (X + Xᴴ)` is positive
semidefinite. -/
theorem PosSemidef.add_sub_add_conjTranspose_of_fromBlocks {n : ℕ}
    (A B X : Matrix (Fin n) (Fin n) ℂ)
    (hM : (fromBlocks A X X.conjTranspose B).PosSemidef) :
    (A + B - (X + X.conjTranspose)).PosSemidef := by
  have hH := hM.isHermitian
  have hblocks := isHermitian_fromBlocks_iff.mp hH
  apply PosSemidef.of_dotProduct_mulVec_nonneg
  · have hXH : (X + X.conjTranspose).IsHermitian := by
      unfold IsHermitian
      simp [conjTranspose_add, conjTranspose_conjTranspose, add_comm]
    exact (hblocks.1.add hblocks.2.2.2).sub hXH
  · intro u
    suffices h : star u ⬝ᵥ ((A + B - (X + X.conjTranspose)) *ᵥ u) =
      star (Sum.elim u (-u)) ⬝ᵥ ((fromBlocks A X X.conjTranspose B) *ᵥ Sum.elim u (-u)) by
      rw [h]
      exact hM.dotProduct_mulVec_nonneg _
    simp only [fromBlocks_mulVec, Sum.elim_comp_inl, Sum.elim_comp_inr,
      Function.star_sumElim, sumElim_dotProduct_sumElim,
      star_neg, neg_dotProduct, mulVec_neg, dotProduct_neg,
      sub_mulVec, add_mulVec, dotProduct_sub, dotProduct_add]
    abel

end Matrix
