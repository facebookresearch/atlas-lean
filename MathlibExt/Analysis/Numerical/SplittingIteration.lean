/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.LinearAlgebra.Matrix.NonsingularInverse

/-! # Stationary iterations from matrix splittings -/

@[expose] public section

namespace Matrix

/-- **Step of a splitting iteration.** For a decomposition `A = M - N` of a square matrix
with nonsingular `M`, the iteration for `A x = b` sends `x` to `M⁻¹ N x + M⁻¹ b`.
See Y. Saad, *Iterative Methods for Sparse Linear Systems*, 2nd ed., §4.1.2. -/
noncomputable def splittingStep {ι 𝕜 : Type*} [Fintype ι] [DecidableEq ι] [Field 𝕜]
    (M N : Matrix ι ι 𝕜) (b x : ι → 𝕜) : ι → 𝕜 :=
  (M⁻¹ * N).mulVec x + (M⁻¹).mulVec b

end Matrix
