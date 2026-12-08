/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.LinearAlgebra.Matrix.Adjugate
public import Mathlib.RingTheory.LocalRing.MaximalIdeal.Basic

/-!
# Matrices over a local domain that are diagonal modulo the maximal ideal

If a square matrix over a local domain has unit diagonal entries and off-diagonal entries in the maximal
ideal, its rows are linearly independent: its reduction to the residue field is an invertible diagonal
matrix, so its determinant is a unit.

## Main declarations

* `Matrix.linearIndependent_rows_of_diag_notMem_maximalIdeal`
-/

@[expose] public section

namespace Matrix

/-- Over a local domain, a square matrix with diagonal entries outside the maximal ideal and
off-diagonal entries inside it has linearly independent rows. -/
theorem linearIndependent_rows_of_diag_notMem_maximalIdeal {R : Type*} [CommRing R] [IsLocalRing R]
    [IsDomain R] {n : ℕ} (E : Matrix (Fin n) (Fin n) R)
    (hdiag : ∀ i, E i i ∉ IsLocalRing.maximalIdeal R)
    (hoffdiag : ∀ i j, i ≠ j → E i j ∈ IsLocalRing.maximalIdeal R) :
    LinearIndependent R (fun i : Fin n => E i) := by
  have hdet_ne : E.det ≠ 0 := by
    intro hdet
    have hmap : (Ideal.Quotient.mk (IsLocalRing.maximalIdeal R)).mapMatrix E =
        Matrix.diagonal (fun i => Ideal.Quotient.mk (IsLocalRing.maximalIdeal R) (E i i)) := by
      ext i j
      simp only [RingHom.mapMatrix_apply, Matrix.map_apply, Matrix.diagonal_apply]
      split_ifs with h
      · subst h; rfl
      · exact Ideal.Quotient.eq_zero_iff_mem.mpr (hoffdiag i j h)
    have hdet_map : (Ideal.Quotient.mk (IsLocalRing.maximalIdeal R)) E.det =
        ∏ i : Fin n, Ideal.Quotient.mk (IsLocalRing.maximalIdeal R) (E i i) := by
      rw [RingHom.map_det, hmap, Matrix.det_diagonal]
    rw [hdet, map_zero] at hdet_map
    have hprod_ne : ∏ i : Fin n, Ideal.Quotient.mk (IsLocalRing.maximalIdeal R) (E i i) ≠ 0 := by
      rw [Finset.prod_ne_zero_iff]
      intro i _
      exact fun h => hdiag i (Ideal.Quotient.eq_zero_iff_mem.mp h)
    exact hprod_ne hdet_map.symm
  rw [Fintype.linearIndependent_iff]
  intro g hg k
  have hvec : ∀ j : Fin n, ∑ i : Fin n, g i * E i j = 0 := by
    intro j
    have := congr_fun hg j
    simp only [Finset.sum_apply, Pi.smul_apply, Pi.zero_apply, smul_eq_mul] at this
    exact this
  suffices h : E.det * g k = 0 from (mul_eq_zero.mp h).resolve_left hdet_ne
  have key : ∀ l : Fin n, ∑ i : Fin n, g i * (E * E.adjugate) i l = 0 := by
    intro l
    simp only [Matrix.mul_apply]
    have heq : ∑ i : Fin n, g i * ∑ j : Fin n, E i j * E.adjugate j l =
               ∑ j : Fin n, (∑ i : Fin n, g i * E i j) * E.adjugate j l := by
      simp_rw [Finset.mul_sum, Finset.sum_mul, ← mul_assoc]
      exact Finset.sum_comm
    rw [heq]
    simp [hvec]
  have hk := key k
  rw [E.mul_adjugate] at hk
  simp only [Matrix.smul_apply, smul_eq_mul, Matrix.one_apply, mul_ite, mul_one, mul_zero,
             Finset.sum_ite_eq', Finset.mem_univ, ite_true] at hk
  rw [mul_comm]
  exact hk

end Matrix
