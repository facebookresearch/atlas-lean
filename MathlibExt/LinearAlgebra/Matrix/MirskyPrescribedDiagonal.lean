/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.LinearAlgebra.Matrix.Charpoly.Coeff
public import Mathlib.LinearAlgebra.Matrix.Block
import Mathlib.LinearAlgebra.Matrix.Transvection
import Mathlib.Tactic.Ring

/-! # Prescribed diagonal and eigenvalues without symmetry

An adjacent lower shear transfers an arbitrary scalar between two diagonal entries, as long
as their connecting superdiagonal entry is one. For a matrix with zeros higher than this
superdiagonal the operation preserves the entire strict upper part. A left-to-right sweep
therefore sets the diagonal, and the trace equality settles the final coordinate.
-/

public section

open Finset Polynomial

namespace Matrix

variable {K : Type*} [Field K] {n : ℕ}

private abbrev seed (a : Fin n → K) : Matrix (Fin n) (Fin n) K :=
  of fun i j ↦ if i = j then a i else if i.val + 1 = j.val then 1 else 0

private abbrev upperPattern (A : Matrix (Fin n) (Fin n) K) :=
  ∀ i j, i < j → A i j = if i.val + 1 = j.val then 1 else 0

-- The invariant is only on the strict upper part: entries well below the diagonal
-- may fill in during elimination and need not be controlled.
private lemma shear (A : Matrix (Fin n) (Fin n) K) (hA : upperPattern A)
    {i j : Fin n} (hadj : i.val + 1 = j.val) (v : K) :
    let S := transvection j i (v - A i i)
    let B := S⁻¹ * A * S
    upperPattern B ∧ B.trace = A.trace ∧ B i i = v ∧ ∀ r, r ≠ i → r ≠ j → B r r = A r r := by
  let c := v - A i i
  let S := transvection j i c
  have hij : i < j := (Fin.lt_def).mpr (by omega)
  have hdet : IsUnit S.det := by
    rw [show S.det = 1 from det_transvection_of_ne j i hij.ne.symm c]; exact isUnit_one
  have inv : S⁻¹ = transvection j i (-c) := by
    apply inv_eq_left_inv
    rw [show S = transvection j i c from rfl, transvection_mul_transvection_same j i hij.ne.symm,
      neg_add_cancel, transvection_zero]
  let C := S⁻¹ * A
  have cr (r t : Fin n) (h : r ≠ j) : C r t = A r t := by
    rw [show C = S⁻¹ * A from rfl, inv, transvection_mul_apply_of_ne j i _ _ h]
  have cj (t : Fin n) : C j t = A j t + (-c) * A i t := by
    rw [show C = S⁻¹ * A from rfl, inv, transvection_mul_apply_same]
  have br (r t : Fin n) (h : t ≠ i) : (C * S) r t = C r t :=
    mul_transvection_apply_of_ne j i _ _ h _ _
  have bi (r : Fin n) : (C * S) r i = C r i + c * C r j := mul_transvection_apply_same ..
  change upperPattern (C * S) ∧ _ ∧ (C * S) i i = _ ∧ _
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro r t hrt
    by_cases ht : t = i
    · subst t; have hrj := (hrt.trans hij).ne
      rw [bi, cr _ _ hrj, cr _ _ hrj, hA _ _ (hrt.trans hij), ite_eq_right (by
        have hr := Fin.lt_def.mp hrt; omega : ¬r.val + 1 = j.val), mul_zero, add_zero, hA _ _ hrt]
    · rw [br _ _ ht]; by_cases hr : r = j
      · subst r; have e := Fin.lt_def.mp hrt
        rw [cj, hA _ _ (hij.trans hrt), ite_eq_right (by omega : ¬i.val + 1 = t.val),
          mul_zero, add_zero, hA _ _ hrt]
      · rw [cr _ _ hr, hA _ _ hrt]
  · change (S⁻¹ * A * S).trace = _
    rw [trace_mul_cycle, S.mul_nonsing_inv hdet, Matrix.one_mul]
  · rw [bi, cr _ _ hij.ne, cr _ _ hij.ne, hA i j hij, ite_eq_left hadj, mul_one]; dsimp [c]; ring
  · intro r hri hrj; exact (br r r hri).trans (cr r r hrj)

private lemma realize (k : ℕ) (A : Matrix (Fin n) (Fin n) K) (d : Fin n → K)
    (hu : upperPattern A) (ht : A.trace = ∑ i, d i) (fixed : ∀ i : Fin n, i.val < k → A i i = d i) :
    ∃ L : Matrix (Fin n) (Fin n) K, L.IsLowerTriangular ∧ (∀ i, L i i = 1) ∧
      ∀ i, (L⁻¹ * A * L) i i = d i := by
  classical
  by_cases hnext : k + 1 < n
  · let i : Fin n := ⟨k, by omega⟩
    let j : Fin n := ⟨k + 1, hnext⟩
    let c := d i - A i i
    let S := transvection j i c
    let B := S⁻¹ * A * S
    have hij : i < j := by change k < k + 1; omega
    obtain ⟨pat, tr, hit, rest⟩ := shear A hu (i := i) (j := j) rfl (d i)
    have hf (r : Fin n) (hr : r.val < k + 1) : B r r = d r := by
      by_cases eq : r = i
      · subst r; exact hit
      · have hri : r.val ≠ k := fun e ↦ eq (Fin.ext e)
        exact (rest r eq (fun h ↦ by subst r; exact (lt_irrefl _ hr))).trans (fixed _ (by omega))
    obtain ⟨V, hV, hdiag, hv⟩ := realize (k + 1) B d pat (tr.trans ht) hf
    have hS : S.IsLowerTriangular := blockTriangular_transvection (b := OrderDual.toDual)
      (show OrderDual.toDual j ≤ OrderDual.toDual i from hij.le) c
    refine ⟨S * V, hS.mul hV, ?_, ?_⟩
    · intro r; by_cases eq : r = j
      · subst r; rw [show S = transvection j i c from rfl, transvection_mul_apply_same, hdiag,
          hV (show OrderDual.toDual j < OrderDual.toDual i from hij), mul_zero, add_zero]
      · exact (transvection_mul_apply_of_ne j i r r eq c V).trans (hdiag r)
    · intro r; simpa only [Matrix.mul_inv_rev, Matrix.mul_assoc, B] using hv r
  · have allDiag (i : Fin n) : A i i = d i := by
      by_cases hi : i.val < k
      · exact fixed _ hi
      · have he : ∑ j, (A j j - d j) = A i i - d i := by
          refine sum_eq_single i (fun j _ hj ↦ ?_) (by simp)
          have hji : j.val ≠ i.val := fun h ↦ hj (Fin.ext h)
          have := j.isLt; have := i.isLt
          rw [fixed _ (by omega), sub_self]
        exact sub_eq_zero.mp (by rw [← he, sum_sub_distrib]; exact sub_eq_zero.mpr ht)
    exact ⟨1, blockTriangular_one, fun _ ↦ one_apply_eq _, fun i ↦ by simpa using allDiag i⟩
termination_by n - k

/-- **Unit lower triangular realization of a prescribed diagonal.**
Let $a,d$ be ordered lists of the same length over a field, with equal totals. Form the upper
bidiagonal matrix $T$ with $a$ on its diagonal and ones immediately above it. There is a
unit lower triangular $L$ for which $L^{-1}TL$ has diagonal $d$ in the prescribed order and
characteristic polynomial $\prod_i(X-a_i)$.

Source: E. A. Carlen and E. H. Lieb, *Short proofs of theorems of Mirsky and Horn on diagonals
and eigenvalues of matrices*, Electronic Journal of Linear Algebra 18 (2009), 438–441,
Theorem 1 and (2)–(3), pp. 439–440, doi:10.13001/1081-3810.1323
(https://journals.uwyo.edu/index.php/ela/article/download/647/647), for complex lists and
the real construction for real lists. The field-general and empty cases are derived here. -/
theorem exists_lower_triangular_conj_bidiagonal (a d : Fin n → K)
    (ht : ∑ i, d i = ∑ i, a i) :
    let T : Matrix (Fin n) (Fin n) K :=
      of fun i j ↦ if i = j then a i else if i.val + 1 = j.val then 1 else 0
    ∃ L : Matrix (Fin n) (Fin n) K, L.IsLowerTriangular ∧ (∀ i, L i i = 1) ∧
      (∀ i, (L⁻¹ * T * L) i i = d i) ∧ (L⁻¹ * T * L).charpoly = ∏ i, (X - C (a i)) := by
  have diagT (i : Fin n) : seed a i i = a i := by simp [seed]
  have tr : (seed a).trace = ∑ i, d i := by simpa [Matrix.trace, diagT] using ht.symm
  have upper : (seed a).IsUpperTriangular := by
    intro i j h; change j < i at h; have := Fin.lt_def.mp h
    simp [seed, h.ne.symm, show ¬i.val + 1 = j.val by omega]
  obtain ⟨L, hl, hd, h⟩ := realize 0 (seed a) d (fun i j hij ↦ by simp [seed, hij.ne]) tr
    (fun _ h ↦ False.elim (Nat.not_lt_zero _ h))
  refine ⟨L, hl, hd, h, ?_⟩
  have hu : IsUnit L.det := by rw [det_of_isLowerTriangular L hl]; simp [hd]
  change (L⁻¹ * seed a * L).charpoly = _
  rw [charpoly_mul_comm, ← Matrix.mul_assoc, L.mul_nonsing_inv hu, Matrix.one_mul,
    charpoly_of_isUpperTriangular _ upper]; simp only [diagT]

/-- **Mirsky's prescribed diagonal and eigenvalues theorem.**
Two lists $a,d$ of equal finite length over a field are the eigenvalues with algebraic
multiplicity and the ordered diagonal of a square matrix over that field if and only if
their totals agree. The eigenvalue list is specified by the characteristic polynomial
$\prod_i(X-a_i)$; no diagonalizability is assumed.

Source: E. A. Carlen and E. H. Lieb, *Short proofs of theorems of Mirsky and Horn on diagonals
and eigenvalues of matrices*, Electronic Journal of Linear Algebra 18 (2009), 438–441,
Theorem 1 and (2), p. 439, doi:10.13001/1081-3810.1323
(https://journals.uwyo.edu/index.php/ela/article/download/647/647), for complex and real
lists. The field-general and empty cases are derived here. -/
theorem exists_matrix_diag_charpoly_iff_sum_eq (a d : Fin n → K) :
    (∃ A : Matrix (Fin n) (Fin n) K, (∀ i, A i i = d i) ∧
      A.charpoly = ∏ i, (X - C (a i))) ↔ ∑ i, d i = ∑ i, a i := by
  constructor
  · rintro ⟨A, hd, he⟩
    have hc : A.charpoly = (diagonal a).charpoly := by simpa only [charpoly_diagonal] using he
    calc
      _ = A.trace := by simp [Matrix.trace, hd]
      _ = (diagonal a).trace := by simp only [trace_eq_neg_charpoly_nextCoeff, hc]
      _ = _ := trace_diagonal a
  · intro h; obtain ⟨L, _, _, hd, hc⟩ := exists_lower_triangular_conj_bidiagonal a d h
    exact ⟨_, hd, hc⟩

end Matrix
