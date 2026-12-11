/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.LinearAlgebra.Matrix.Splitting
public import Mathlib.Analysis.RCLike.Basic
import Mathlib.LinearAlgebra.Matrix.Block

/-!
# Jacobi, Gauss–Seidel and successive overrelaxation splittings

Suppose every diagonal entry of `A` is nonzero. Write `A = D - E - F`, where `D` is its
diagonal and `-E` and `-F` are its strictly lower and upper parts. Jacobi uses `M = D`,
forward Gauss–Seidel uses `M = D - E`, and SOR with nonzero real weight `ω` uses `M = D/ω - E`.
In each case `M` is nonsingular.

## References

* J. Demmel, *Math 221: Applied Numerical Linear Algebra*, Berkeley, Fall 2024,
  [Lecture 12, Splitting Methods](https://people.eecs.berkeley.edu/~demmel/ma221_Fall24/Lectures/Lecture_12.txt).
* Y. Saad, *Iterative Methods for Sparse Linear Systems*, 2nd ed., §§4.1.2, 4.2.
-/

@[expose] public section

namespace Matrix.Splitting

variable {ι K : Type*} [Fintype ι] [DecidableEq ι] [Field K]

/-- If every diagonal entry of `B` is nonzero, the Jacobi splitting takes the diagonal of `B`
as its left matrix and the negative off-diagonal part of `B` as its right matrix. -/
def jacobi (B : Matrix ι ι K) (hd : ∀ i, B i i ≠ 0) : Splitting B where
  left := diagonal B.diag
  right := diagonal B.diag - B
  isUnit_left_det := by simpa [det_diagonal, Finset.prod_ne_zero_iff] using hd
  sub_eq := sub_sub_cancel _ _

section Ordered

variable {n : Type*} [Fintype n] [LinearOrder n] (B : Matrix n n K)

/-- Keep the strictly lower entries of `B` and prescribe the diagonal. Entries above the
diagonal vanish. -/
def lowerWithDiagonal (d : n → K) : Matrix n n K :=
  Matrix.of fun i j ↦ if j < i then B i j else if i = j then d i else 0

/-- If every replacement diagonal entry `d i` is nonzero, `lowerWithDiagonal B d` is nonsingular. -/
theorem isUnit_det_lowerWithDiagonal (d : n → K) (hd : ∀ i, d i ≠ 0) :
    IsUnit (lowerWithDiagonal B d).det := by
  have htri : (lowerWithDiagonal B d).IsLowerTriangular := by
    intro i j (h : i < j)
    simp [lowerWithDiagonal, not_lt_of_gt h, h.ne]
  rw [det_of_isLowerTriangular _ htri]
  simpa [lowerWithDiagonal, Finset.prod_ne_zero_iff] using hd

/-- If every diagonal entry of `B` is nonzero, forward Gauss–Seidel takes the diagonal and
strictly lower entries of `B` as its left matrix, with zeros above the diagonal. -/
def gaussSeidel (hd : ∀ i, B i i ≠ 0) : Splitting B where
  left := lowerWithDiagonal B B.diag
  right := lowerWithDiagonal B B.diag - B
  isUnit_left_det := isUnit_det_lowerWithDiagonal B _ hd
  sub_eq := sub_sub_cancel _ _

end Ordered

section Relaxation

variable {n 𝕜 : Type*} [Fintype n] [LinearOrder n] [RCLike 𝕜] (B : Matrix n n 𝕜)

/-- If every diagonal entry of `B` is nonzero, successive overrelaxation with nonzero real
weight `ω` divides the diagonal of the Gauss–Seidel left matrix by `ω`, leaving its strictly
lower entries unchanged. -/
noncomputable def sor (hd : ∀ i, B i i ≠ 0) (ω : ℝ) (hω : ω ≠ 0) : Splitting B where
  left := lowerWithDiagonal B fun i ↦ B i i / (ω : 𝕜)
  right := (lowerWithDiagonal B fun i ↦ B i i / (ω : 𝕜)) - B
  isUnit_left_det := isUnit_det_lowerWithDiagonal B _ fun i ↦
    div_ne_zero (hd i) (RCLike.ofReal_ne_zero.mpr hω)
  sub_eq := sub_sub_cancel _ _

/-- If every diagonal entry of `B` is nonzero, SOR with weight `1` agrees with forward
Gauss–Seidel on both sides of the splitting. -/
@[simp] theorem sor_one (hd : ∀ i, B i i ≠ 0) : sor B hd 1 one_ne_zero = gaussSeidel B hd := by
  simp [sor, gaussSeidel]
  rfl

end Relaxation
end Matrix.Splitting
