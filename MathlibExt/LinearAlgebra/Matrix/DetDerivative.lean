/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Algebra.Polynomial.Derivative
public import Mathlib.LinearAlgebra.Matrix.Adjugate
public import Mathlib.LinearAlgebra.Matrix.Trace

/-!
# Jacobi's determinant formula for polynomial matrices

These proofs are adapted from this repository's formalization of Gié, Pinczon and
Ushirobira's paper *Back to the Amitsur-Levitzki theorem: a super version for the
orthosymplectic Lie superalgebra osp(1, 2n)* (arXiv:math/0309418),
`FormalizedPapers/Algebra/GiePinczonUshirobira2003/OspAmitsurLevitzki/StandardIdentity.lean`.
-/

namespace Matrix

open Polynomial

private theorem det_eq_sum_prod_row {R : Type*} [CommRing R] {I : Type*} [Fintype I] [DecidableEq I]
    (A : Matrix I I R) :
    A.det = ∑ σ : Equiv.Perm I, (σ.sign : R) * ∏ i, A i (σ i) := by
  simpa only [det_transpose, transpose_apply] using (det_apply' A.transpose)

/-- The formal polynomial derivative of a determinant is the sum of determinants obtained by
differentiating one row at a time. -/
public theorem derivative_det_eq_sum_det_updateRow
    {R : Type*} [CommRing R] {I : Type*} [Fintype I] [DecidableEq I]
    (A : Matrix I I R[X]) :
    derivative A.det = ∑ i, (A.updateRow i (fun j => derivative (A i j))).det := by
  classical
  simp only [det_eq_sum_prod_row, map_sum, derivative_mul, derivative_intCast,
    zero_mul, zero_add, derivative_prod_finset, Finset.mul_sum]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro i hi
  apply Finset.sum_congr rfl
  intro σ hσ
  congr 1
  rw [← Finset.mul_prod_erase _ _ (Finset.mem_univ i)]
  simp only [updateRow_self]
  rw [mul_comm]
  congr 1
  apply Finset.prod_congr rfl
  intro j hj
  simp only [Matrix.updateRow_apply, ite_eq_right (Finset.mem_erase.mp hj).1]

/-- For a polynomial matrix, Jacobi's formula expresses the determinant derivative as the
trace of the adjugate multiplied by the entrywise derivative. -/
public theorem derivative_det_eq_trace_adjugate_mul
    {R : Type*} [CommRing R] {I : Type*} [Fintype I] [DecidableEq I]
    (A : Matrix I I R[X]) :
    derivative A.det = trace (A.adjugate * (of fun i j => derivative (A i j))) := by
  rw [derivative_det_eq_sum_det_updateRow]
  simp only [trace, diag_apply, Matrix.mul_apply]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro i hi
  rw [← cramer_transpose_apply, cramer_eq_adjugate_mulVec, ← adjugate_transpose]
  rfl

end Matrix
