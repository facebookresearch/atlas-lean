/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.LinearAlgebra.Matrix.Charpoly.Coeff
import Mathlib.RingTheory.PowerSeries.Basic
import MathlibExt.LinearAlgebra.Matrix.DetDerivative

/-!
# Newton's trace identities for matrices

These proofs are adapted from this repository's formalization of Gié, Pinczon and
Ushirobira's paper *Back to the Amitsur-Levitzki theorem: a super version for the
orthosymplectic Lie superalgebra osp(1, 2n)* (arXiv:math/0309418),
`FormalizedPapers/Algebra/GiePinczonUshirobira2003/OspAmitsurLevitzki/StandardIdentity.lean`.
-/

namespace Matrix

open Polynomial

private def resolvent {R : Type*} [CommRing R] {I : Type*} [Fintype I] [DecidableEq I]
    (D : Matrix I I R) : Matrix I I (PowerSeries R) :=
  of fun i j => PowerSeries.mk fun k => (D ^ k) i j

private theorem resolvent_left {R : Type*} [CommRing R] {I : Type*} [Fintype I] [DecidableEq I]
    (D : Matrix I I R) :
    (1 - (PowerSeries.X : PowerSeries R) • D.map PowerSeries.C) * resolvent D = 1 := by
  ext i j k
  cases k with
  | zero =>
      simp [resolvent, Matrix.mul_apply, PowerSeries.coeff_mul,
        PowerSeries.coeff_zero_eq_constantCoeff, PowerSeries.constantCoeff, Matrix.one_apply]
  | succ k =>
      rw [sub_mul, one_mul]
      simp only [Matrix.sub_apply, map_sub, resolvent, of_apply, PowerSeries.coeff_mk,
        smul_mul, Matrix.smul_apply, smul_eq_mul, PowerSeries.coeff_succ_X_mul, Matrix.mul_apply,
        map_sum, map_apply, PowerSeries.coeff_C_mul]
      rw [← Matrix.mul_apply, ← pow_succ', sub_self]
      by_cases hij : i = j <;> simp [Matrix.one_apply, hij, PowerSeries.coeff_one]

private theorem adjugate_resolvent {R : Type*} [CommRing R] {I : Type*} [Fintype I] [DecidableEq I]
    (D : Matrix I I R) :
    ((1 - (X : R[X]) • D.map C).adjugate).map
      (Polynomial.coeToPowerSeries.ringHom : R[X] →+* PowerSeries R) =
        (D.charpolyRev : PowerSeries R) • resolvent D := by
  let f : R[X] →+* PowerSeries R := Polynomial.coeToPowerSeries.ringHom
  let L : Matrix I I R[X] := 1 - (X : R[X]) • D.map C
  have hf : L.map f = 1 - (PowerSeries.X : PowerSeries R) • D.map PowerSeries.C := by
    apply Matrix.ext
    intro i j
    change ((L i j : R[X]) : PowerSeries R) = _
    by_cases hij : i = j <;>
      simp only [L, Matrix.map_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul,
        Matrix.one_apply, hij, ite_true, ite_false, Polynomial.coe_sub,
        Polynomial.coe_mul, Polynomial.coe_X, Polynomial.coe_C, Polynomial.coe_one,
        Polynomial.coe_zero]
  have h := congrArg (fun A : Matrix I I R[X] => A.map f) (Matrix.adjugate_mul L)
  rw [Matrix.map_mul, hf] at h
  have he : (L.det • (1 : Matrix I I R[X])).map f =
      (D.charpolyRev : PowerSeries R) • (1 : Matrix I I (PowerSeries R)) := by
    ext i j : 2
    by_cases hij : i = j <;> simp [hij, L, Matrix.charpolyRev, f]
  rw [he] at h
  calc
    L.adjugate.map f = L.adjugate.map f *
        ((1 - (PowerSeries.X : PowerSeries R) • D.map PowerSeries.C) * resolvent D) := by
          rw [resolvent_left, mul_one]
    _ = (D.charpolyRev : PowerSeries R) • resolvent D := by
      rw [← mul_assoc, h, smul_mul, one_mul]

private theorem derivative_charpolyRev
    {R : Type*} [CommRing R] {I : Type*} [Fintype I] [DecidableEq I]
    (D : Matrix I I R) :
    derivative D.charpolyRev = - trace ((1 - (X : R[X]) • D.map C).adjugate * D.map C) := by
  rw [Matrix.charpolyRev, derivative_det_eq_trace_adjugate_mul]
  have h : (of fun i j => derivative ((1 - (X : R[X]) • D.map C) i j)) = -D.map C := by
    ext i j : 2
    by_cases caseh : i = j <;> simp [Matrix.one_apply, caseh]
  rw [h, mul_neg, trace_neg]

/-- Newton's trace recurrence for the coefficients of the reversed characteristic polynomial.
The successor index ranges over all positive degrees, including those above the matrix size. -/
public theorem coeff_charpolyRev_succ_mul_eq_neg_sum
    {R : Type*} [CommRing R] {I : Type*} [Fintype I] [DecidableEq I]
    (D : Matrix I I R) (k : ℕ) :
    D.charpolyRev.coeff (k + 1) * (k + 1) =
      - ∑ u ∈ Finset.antidiagonal k, D.charpolyRev.coeff u.1 * trace (D ^ (u.2 + 1)) := by
  have h := congrArg (fun p : R[X] => (PowerSeries.coeff k) (p : PowerSeries R))
    (derivative_charpolyRev D)
  simp only [Polynomial.coeff_coe, Polynomial.coeff_derivative] at h
  rw [h]
  rw [Polynomial.coeff_neg]
  congr 1
  have hp := adjugate_resolvent D
  have ht : ((1 - (X : R[X]) • D.map C).adjugate * D.map C).map
      (Polynomial.coeToPowerSeries.ringHom : R[X] →+* PowerSeries R) =
      (D.charpolyRev : PowerSeries R) • (resolvent D * D.map PowerSeries.C) := by
    rw [Matrix.map_mul, hp, smul_mul]
    congr 2
    ext i j
    simp
  have hc := congrArg (fun A : Matrix I I (PowerSeries R) => (PowerSeries.coeff k) (trace A)) ht
  change (PowerSeries.coeff k) (trace (((1 - (X : R[X]) • D.map C).adjugate * D.map C).map
      (fun p : R[X] => (p : PowerSeries R)))) = _ at hc
  simp only [trace, diag_apply, Matrix.map_apply, map_sum, Polynomial.coeff_coe] at hc
  simp only [trace, diag_apply, Polynomial.finsetSum_coeff]
  simp only [Matrix.smul_apply, smul_eq_mul, PowerSeries.coeff_mul] at hc
  simp only [Matrix.mul_apply, map_sum, Matrix.map_apply, PowerSeries.coeff_mul_C,
    resolvent, of_apply, PowerSeries.coeff_mk] at hc
  simp only [Matrix.mul_apply, Matrix.map_apply]
  rw [hc, Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro u hu
  simp only [Polynomial.coeff_coe, ← Finset.mul_sum, ← Matrix.mul_apply, ← pow_succ]

/-- Reversing the characteristic polynomial lists its coefficients in descending order,
with zero coefficients past the matrix size. -/
private theorem coeff_charpolyRev_eq
    {R : Type*} [CommRing R] {I : Type*} [Fintype I] [DecidableEq I]
    (A : Matrix I I R) (k : ℕ) :
    A.charpolyRev.coeff k =
      if k ≤ Fintype.card I then A.charpoly.coeff (Fintype.card I - k) else 0 := by
  nontriviality R
  rw [← reverse_charpoly]
  by_cases hk : k ≤ Fintype.card I
  · rw [ite_eq_left hk, coeff_reverse, charpoly_natDegree_eq_dim, revAt_le hk]
  · rw [ite_eq_right hk]
    exact coeff_eq_zero_of_natDegree_lt
      (lt_of_le_of_lt (A.charpoly.reverse_natDegree_le.trans A.charpoly_natDegree_eq_dim.le)
        (Nat.lt_of_not_ge hk))

/-- Cayley–Hamilton written as a convolution with the coefficients of the reversed
characteristic polynomial. -/
public theorem sum_antidiagonal_coeff_charpolyRev_smul_pow_eq_zero
    {R : Type*} [CommRing R] {I : Type*} [Fintype I] [DecidableEq I]
    (A : Matrix I I R) :
    ∑ u ∈ Finset.antidiagonal (Fintype.card I), A.charpolyRev.coeff u.1 • A ^ u.2 = 0 := by
  nontriviality R
  rw [← Finset.Nat.sum_antidiagonal_swap (f := fun u => A.charpolyRev.coeff u.1 • A ^ u.2),
    Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk]
  rw [← aeval_self_charpoly A, aeval_eq_sum_range, charpoly_natDegree_eq_dim]
  refine Finset.sum_congr rfl fun j hj => ?_
  have hj' : j ≤ Fintype.card I := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
  simp only [Prod.swap, coeff_charpolyRev_eq, ite_eq_left (Nat.sub_le _ _), Nat.sub_sub_self hj']

/-- Newton's trace recurrence for the coefficients of the characteristic polynomial in descending
order. A coefficient past the matrix size is read as zero. -/
public theorem coeff_charpoly_mul_add_sum_trace_eq_zero
    {R : Type*} [CommRing R] {I : Type*} [Fintype I] [DecidableEq I]
    (A : Matrix I I R) {k : ℕ}
    (hk : 1 ≤ k) :
    (k : R) * (if k ≤ Fintype.card I then A.charpoly.coeff (Fintype.card I - k) else 0) +
      ∑ j ∈ Finset.Icc 1 k, trace (A ^ j) *
        (if k - j ≤ Fintype.card I then A.charpoly.coeff (Fintype.card I - (k - j)) else 0) =
      0 := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : k ≠ 0)
  simp_rw [← coeff_charpolyRev_eq]
  have hsum :
      (∑ j ∈ Finset.Icc 1 (k + 1), trace (A ^ j) * A.charpolyRev.coeff (k + 1 - j)) =
        ∑ u ∈ Finset.antidiagonal k, A.charpolyRev.coeff u.1 * trace (A ^ (u.2 + 1)) := by
    rw [← Finset.Nat.sum_antidiagonal_swap
      (f := fun u => A.charpolyRev.coeff u.1 * trace (A ^ (u.2 + 1))),
      Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk]
    refine Finset.sum_bij (fun j _ => j - 1) ?_ ?_ ?_ ?_
    · intro j hj
      simp only [Finset.mem_Icc] at hj
      simp only [Finset.mem_range, Nat.succ_eq_add_one]
      omega
    · intro i hi j hj hij
      simp only [Finset.mem_Icc] at hi hj
      omega
    · intro j hj
      simp only [Finset.mem_range, Nat.succ_eq_add_one] at hj
      exact ⟨j + 1, Finset.mem_Icc.mpr ⟨by omega, by omega⟩, by omega⟩
    · intro j hj
      simp only [Finset.mem_Icc] at hj
      change trace (A ^ j) * A.charpolyRev.coeff (k + 1 - j) =
        A.charpolyRev.coeff (k - (j - 1)) * trace (A ^ (j - 1 + 1))
      rw [show k - (j - 1) = k + 1 - j by omega, show j - 1 + 1 = j by omega, mul_comm]
  rw [hsum, Nat.cast_succ, mul_comm (↑k + 1 : R),
    coeff_charpolyRev_succ_mul_eq_neg_sum, neg_add_cancel]

end Matrix
