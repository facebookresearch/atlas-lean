/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.LinearAlgebra.Matrix.NonsingularInverse

/-!
# Nonsingular matrix splittings

A splitting `A = M - N` with `M` nonsingular specifies a linear system to solve at each step of
stationary iteration. The coefficient matrix `A` itself need not be invertible.

## References

* J. Demmel, *Math 221: Applied Numerical Linear Algebra*, Berkeley, Fall 2024,
  [Lecture 12, Splitting Methods](https://people.eecs.berkeley.edu/~demmel/ma221_Fall24/Lectures/Lecture_12.txt).
-/

@[expose] public section

namespace Matrix

variable {ι K : Type*} [Fintype ι] [DecidableEq ι] [Field K]

/-- A splitting `A = M - N` with nonsingular left matrix `M`. -/
structure Splitting (A : Matrix ι ι K) where
  /-- The matrix solved against in each sweep. -/
  left : Matrix ι ι K
  /-- The matrix applied to the old iterate. -/
  right : Matrix ι ι K
  isUnit_left_det : IsUnit left.det
  sub_eq : left - right = A

namespace Splitting

variable {A : Matrix ι ι K} (s : Splitting A)

/-- The iteration matrix of a splitting is the product `M⁻¹ N`. -/
noncomputable def iterationMatrix : Matrix ι ι K := s.left⁻¹ * s.right

/-- The iteration matrix also has the residual-correction form `I - M⁻¹ A`. -/
theorem iterationMatrix_eq : s.iterationMatrix = 1 - s.left⁻¹ * A := by
  obtain ⟨M, N, hM, rfl⟩ := s
  change M⁻¹ * N = 1 - M⁻¹ * (M - N)
  rw [mul_sub, M.nonsing_inv_mul hM, sub_sub_cancel]

end Splitting
end Matrix
