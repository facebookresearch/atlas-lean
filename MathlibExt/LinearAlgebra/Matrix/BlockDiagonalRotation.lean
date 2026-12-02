/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Data.Matrix.Block
public import MathlibExt.LinearAlgebra.Matrix.PlanarRotation

/-!
# Block-diagonal rotation matrices

For `1 ≤ k`, a family of real angles `θ : Fin k → ℝ` determines an orthogonal matrix at each
real position `m`, by placing the rotations through `m * θ j` on the diagonal. Transposing the
matrix at `m` and multiplying by the matrix at another real position `n` gives the matrix at
`n - m`. The proof applies the planar rotation identities block by block.

## References

- Jianlin Su, Murtadha Ahmed, Yu Lu, Shengfeng Pan, Wen Bo and Yunfeng Liu,
  *RoFormer: Enhanced transformer with Rotary Position Embedding*, Neurocomputing 568 (2024),
  article 127063. See arXiv:2104.09864 (v5), §3.2.2, equations (15)–(16) and the paragraph
  immediately after (16). The source uses integer positions and a prescribed angle family;
  here both the positions and the angles can be arbitrary reals.
-/

namespace MetaMathlibExt.Matrix

open _root_.Matrix

/-- **Block-diagonal rotation matrices.** Let `1 ≤ k` and let `θ : Fin k → ℝ` be real angles.
For each real `t`, let `R t` be the real matrix on `Fin 2 × Fin k` whose block `j` is
`planarRotation (t * θ j)`. The second coordinate selects the block, the first selects a
coordinate within it, and entries between distinct blocks are zero. For any real `m` and `n`,
`(R m)ᵀ * R m = 1` (orthogonality) and `(R m)ᵀ * R n = R (n - m)`.

Source: Su et al., *RoFormer: Enhanced transformer with Rotary Position Embedding*,
arXiv:2104.09864 (v5), §3.2.2, equations (15)–(16) and the paragraph after (16),
generalized to arbitrary real positions and angles. -/
public theorem blockDiagonal_planarRotation_identities {k : ℕ} (_hk : 1 ≤ k)
    (θ : Fin k → ℝ) (m n : ℝ) :
    let R := fun t : ℝ ↦ blockDiagonal (fun j : Fin k ↦ planarRotation (t * θ j))
    (R m)ᵀ * R m = 1 ∧ (R m)ᵀ * R n = R (n - m) := by
  dsimp only
  simp only [blockDiagonal_transpose, ← blockDiagonal_mul]
  constructor
  · rw [← blockDiagonal_one (o := Fin k) (m := Fin 2) (α := ℝ)]
    apply congrArg blockDiagonal
    funext j
    exact (planarRotation_identities 0 0 (m * θ j)).2.2.2.1
  · apply congrArg blockDiagonal
    funext j
    rw [sub_mul]
    exact (planarRotation_identities (m * θ j) (n * θ j) 0).2.2.2.2.2.2.1

end MetaMathlibExt.Matrix
