/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Combinatorics.Enumerative.SquareBoardBishopPolynomial
import Mathlib.Algebra.Group.ForwardDiff
import Mathlib.Algebra.Polynomial.BigOperators
import Mathlib.Algebra.Polynomial.Degree.Lemmas
import Mathlib.Tactic.NormNum

/-! # Finite differences for the two board parities -/

open MetaMathlibExt Finset Polynomial

-- On an arithmetic progression of board sizes of step two, the parity is fixed.
-- Thus the (2k+1)-st forward difference of the counts is zero, even at small boards.
private lemma on_progression (m k : ℕ) : ∃ P : Polynomial ℂ, P.natDegree ≤ 2 * k ∧
    ∀ t : ℕ, P.eval (t : ℂ) = (bishopsSquare (2 * t + m) k : ℂ) := by
  let a (d : ℕ) := ∑ j ∈ range (k + 1), ∑ i ∈ range (d + 1),
    bishopColorQuasiCoeff j i (-((m % 2 : ℕ) : ℂ)) *
      bishopColorQuasiCoeff (k - j) (d - i) (m % 2 : ℕ)
  let L : Polynomial ℂ := C 2 * X + C (m : ℂ)
  refine ⟨∑ d ∈ range (2 * k + 1), C (a d) * L ^ d, ?_, ?_⟩
  · have hL : L.natDegree ≤ 1 := by
      apply (natDegree_add_le _ _).trans; simp
    apply natDegree_sum_le_of_forall_le; intro d hd
    have deg := natDegree_mul_le (p := C (a d)) (q := L ^ d)
    simp only [natDegree_C, zero_add] at deg
    exact (deg.trans (natDegree_pow_le.trans (Nat.mul_le_mul_left d hL))).trans (by simpa using hd)
  · intro t; rw [bishopsSquare_eq_quasi, Nat.mul_add_mod, eval_finsetSum]
    apply sum_congr rfl; intro d _
    simp only [eval_mul, eval_C, eval_pow, L, eval_add, eval_X, Nat.cast_add, Nat.cast_mul,
      Nat.cast_ofNat]; rfl

private lemma difference_cast (P : Polynomial ℂ) (r : ℕ) (t : ℕ) :
    (fwdDiff 1)^[r] (fun i : ℕ ↦ P.eval (i : ℂ)) t = (fwdDiff 1)^[r] P.eval (t : ℂ) := by
  induction r generalizing t with
  | zero => rfl
  | succ r ih => simp only [Function.iterate_succ_apply', fwdDiff, ih, Nat.cast_add, Nat.cast_one]

example (m k : ℕ) :
    (fwdDiff 1)^[2 * k + 1] (fun t : ℕ ↦ (bishopsSquare (2 * t + m) k : ℂ)) = 0 := by
  obtain ⟨P, hd, h⟩ := on_progression m k
  funext t; simp_rw [← h]
  rw [difference_cast, Polynomial.fwdDiff_iter_eq_zero_of_degree_lt (by omega : P.natDegree < 2 * k + 1)]
  rfl

-- Mixing the parities is different: the seventh unit-step difference for three bishops
-- is already nonzero at the empty board. Use the independent Stirling count for its values.
example : (fwdDiff 1)^[7] (fun m : ℕ ↦ (bishopsSquare m 3 : ℤ)) 0 = 16 := by
  rw [fwdDiff_iter_eq_sum_shift]
  norm_num [sum_range_succ, Nat.choose, zsmul_eq_mul, bishopsSquare_eq_sum, extStirlingSecond,
    Nat.stirlingFirst, Nat.stirlingSecond]
