/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.LinearAlgebra.Matrix.PosDef
public import Mathlib.LinearAlgebra.Matrix.Stochastic

/-!
# Invariant-subspace compression of transition matrices

The weighted compression represents a transition matrix on an invariant space of membership
vectors. See Lange et al., *CellRank for directed single-cell fate mapping*, Nature Methods 19
(2022), 159–170, Methods, DOI: 10.1038/s41592-021-01346-6.
-/

@[expose] public section

namespace Matrix

/-- Weighted compression of a real square matrix `P` to the columns of `χ`, with weight matrix
`D`. This uses the nonsingular matrix inverse, which is zero when the Gram matrix is singular. -/
noncomputable def invariantCompression {ι κ : Type*} [Fintype ι] [Fintype κ] [DecidableEq κ]
    (P D : Matrix ι ι ℝ) (χ : Matrix ι κ ℝ) : Matrix κ κ ℝ :=
  (χᵀ * D * χ)⁻¹ * (χᵀ * D * P * χ)

end Matrix
