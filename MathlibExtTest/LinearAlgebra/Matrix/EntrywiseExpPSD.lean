/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.LinearAlgebra.Matrix.EntrywiseExpPSD

/-!
# Tests for the entrywise exponential of a positive semidefinite matrix
-/

namespace MathlibExtTest.LinearAlgebra.Matrix.EntrywiseExpPSD

open _root_.Matrix MathlibExt.LinearAlgebra.Matrix.EntrywiseExpPSD

/-- A rank-one Gram matrix $v v^T$ stays positive semidefinite after the entrywise
exponential. -/
example (v : Fin 3 → ℝ) : ((vecMulVec v v).map Real.exp).PosSemidef :=
  posSemidef_map_exp (by simpa using posSemidef_vecMulVec_self_star v)

/-- The identity matrix: the matrix with $e$ on the diagonal and $1$ elsewhere is positive
semidefinite. -/
example : ((1 : Matrix (Fin 4) (Fin 4) ℝ).map Real.exp).PosSemidef :=
  posSemidef_map_exp PosSemidef.one

/-- The result can be iterated. -/
example {A : Matrix (Fin 2) (Fin 2) ℝ} (hA : A.PosSemidef) :
    ((A.map Real.exp).map Real.exp).PosSemidef :=
  posSemidef_map_exp (posSemidef_map_exp hA)

/-- The quadratic form of the entrywise exponential is nonnegative. -/
example {ι : Type*} [Fintype ι] [DecidableEq ι] {A : Matrix ι ι ℝ} (hA : A.PosSemidef)
    (x : ι → ℝ) : 0 ≤ x ⬝ᵥ (A.map Real.exp *ᵥ x) := by
  simpa using (posSemidef_map_exp hA).dotProduct_mulVec_nonneg x

/-- The empty index type is allowed. -/
example (A : Matrix (Fin 0) (Fin 0) ℝ) (hA : A.PosSemidef) : (A.map Real.exp).PosSemidef :=
  posSemidef_map_exp hA

/-- The general form allows an infinite index set: the all-ones matrix indexed by `ℕ`, the
entrywise exponential of the zero matrix, is positive semidefinite. -/
example : ((0 : Matrix ℕ ℕ ℝ).map Real.exp).PosSemidef :=
  PosSemidef.map_exp PosSemidef.zero

end MathlibExtTest.LinearAlgebra.Matrix.EntrywiseExpPSD
