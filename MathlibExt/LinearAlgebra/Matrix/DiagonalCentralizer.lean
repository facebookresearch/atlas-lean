/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.LinearAlgebra.Matrix.IsDiag

/-!
# Matrices commuting with a diagonal matrix with distinct entries

When nonzero factors cancel, comparing entries of the two products shows that a nonzero entry of a
commuting matrix can only connect indices with equal diagonal entries.

## Main results

* `Matrix.commute_diagonal_left_iff_of_injective`: over a commutative semiring in which nonzero
  factors cancel, the centralizer of a finite diagonal matrix with distinct entries consists of
  the diagonal matrices.
-/

public section

namespace Matrix

/-- **Centralizer of a diagonal matrix with distinct entries.** Let $R$ be a commutative semiring
in which nonzero factors cancel, and let $D$ be the diagonal matrix of a family of pairwise
distinct scalars indexed by a finite set. A square matrix $B$ over $R$ on the same index set
satisfies $DB=BD$ if and only if all off-diagonal entries of $B$ vanish.

Source: posed as an exercise in S. Axler, *Linear Algebra Done Right*, 4th ed., Springer, 2024,
[§5D, Exercise 13, p. 173](https://linear.axler.net/LADR4e.pdf#page=187), for real or complex
matrices. The extension to commutative semirings with cancellation of nonzero factors is
derived here. -/
theorem commute_diagonal_left_iff_of_injective {R n : Type*} [CommSemiring R] [IsCancelMulZero R]
    [Fintype n] [DecidableEq n] (d : n → R) (hd : Function.Injective d) (B : Matrix n n R) :
    Commute (diagonal d) B ↔ B.IsDiag := by
  constructor
  · intro h i j hij
    by_contra hne
    have he := congrArg (fun A : Matrix n n R ↦ A i j) h.eq
    rw [diagonal_mul, mul_diagonal, mul_comm (B i j)] at he
    exact hij (hd (mul_right_cancel₀ hne he))
  · intro hB
    rw [← hB.diagonal_diag]
    exact commute_diagonal d B.diag

end Matrix
