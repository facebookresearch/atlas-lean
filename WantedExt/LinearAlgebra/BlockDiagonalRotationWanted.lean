/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Batteries.Util.ProofWanted
public import Mathlib.Data.Matrix.Block
public import MathlibExt.LinearAlgebra.Matrix.PlanarRotation

/-! # Block-diagonal rotation matrices -/

namespace WantedExt.LinearAlgebra.BlockDiagonalRotationWanted

open Matrix
open MetaMathlibExt.Matrix (planarRotation)

/-- The real `2k × 2k` matrix with planar blocks `planarRotation (m * Θ j)`.
The index `(i, j)` denotes coordinate `i` within block `j`. -/
@[expose] public noncomputable def blockDiagonalRotation (k : ℕ) (Θ : Fin k → ℝ) (m : ℝ) :
    Matrix (Fin 2 × Fin k) (Fin 2 × Fin k) ℝ :=
  Matrix.blockDiagonal fun j => planarRotation (m * Θ j)

/-- **Block-diagonal rotation identities.** For a positive number of planar blocks,
the block-diagonal rotation matrix is orthogonal, and the transpose at `m` times
the matrix at `n` is the matrix at `n - m`. Angles and parameters are arbitrary real numbers.

Source: J. Su, Y. Lu, S. Pan, A. Murtadha, B. Wen and Y. Liu,
*RoFormer: Enhanced Transformer with Rotary Position Embedding*, arXiv:2104.09864
(version 5), Section 3.2.2, equations (15)–(16) and the following orthogonality sentence. -/
public theorem_wanted block_diagonal_rotation_identities (k : ℕ) (_hk : 1 ≤ k)
    (Θ : Fin k → ℝ) (m n : ℝ) :
    (blockDiagonalRotation k Θ m)ᵀ * blockDiagonalRotation k Θ m = 1 ∧
    (blockDiagonalRotation k Θ m)ᵀ * blockDiagonalRotation k Θ n =
      blockDiagonalRotation k Θ (n - m)

end WantedExt.LinearAlgebra.BlockDiagonalRotationWanted
