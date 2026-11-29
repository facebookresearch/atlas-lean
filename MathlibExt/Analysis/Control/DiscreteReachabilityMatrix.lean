/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Data.Matrix.Mul

import Mathlib.Algebra.BigOperators.Pi
import Mathlib.Data.Fintype.BigOperators

/-!
# Finite-horizon reachability matrices

## References

* Eduardo D. Sontag, *Mathematical Control Theory: Deterministic Finite Dimensional Systems*,
  2nd ed., Texts in Applied Mathematics 6, Springer, 1998, Section 3.2, equation (3.1), p. 88.
  We use the same block ordering for any horizon, including zero.
-/

open Matrix

@[expose] public section

namespace MathlibExt.Analysis.Control

variable {K : Type*} [Semiring K] {n m N : ℕ}

/-- **Finite-horizon reachability matrix.** The column with index `(j, a)` is column `a`
of `A ^ j * B`, so the `N` blocks are `[B, A * B, …, A ^ (N - 1) * B]` in order.
At `N = 0` there are no columns. This is Sontag's equation (3.1) with `N` in place of `n`,
over any semiring. -/
def reachabilityMatrix (A : Matrix (Fin n) (Fin n) K) (B : Matrix (Fin n) (Fin m) K)
    (N : ℕ) : Matrix (Fin n) (Fin N × Fin m) K :=
  Matrix.of fun i (j, a) => (A ^ (j : ℕ) * B) i a

/-- **Action of the reachability matrix.** Over a semiring, multiplying the matrix with `N`
blocks by a vector `v` indexed by time block and input coordinate gives the sum of
`(A ^ j * B) *ᵥ (fun a => v (j, a))` over `j : Fin N`. For `N = 0` the sum is zero. -/
theorem reachabilityMatrix_mulVec (A : Matrix (Fin n) (Fin n) K) (B : Matrix (Fin n) (Fin m) K)
    (v : Fin N × Fin m → K) :
    reachabilityMatrix A B N *ᵥ v = ∑ j : Fin N, (A ^ (j : ℕ) * B) *ᵥ (fun a => v (j, a)) := by
  ext i
  simp only [Matrix.mulVec, dotProduct, reachabilityMatrix, Matrix.of_apply,
    Fintype.sum_prod_type, Finset.sum_apply]

end MathlibExt.Analysis.Control
