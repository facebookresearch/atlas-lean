/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Analysis.Matrix.Normed
public import Mathlib.LinearAlgebra.Matrix.Charpoly.Basic
public import Mathlib.Algebra.Star.SelfAdjoint
import MathlibExt.LinearAlgebra.Matrix.Factorizations.Schur
import Mathlib.Algebra.Star.UnitaryStarAlgAut
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Analysis.Complex.Norm
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Henrici's distance bound for normal matrices

Discard the strictly upper part in a unitary Schur basis. Centered index weights turn the
diagonal of the self-commutator into a sum of squared entry norms times their distances from
the diagonal. Cauchy–Schwarz gives the bound, with its dimension factor equal to the sum of
the squared centered indices.
-/

open Finset
open scoped Matrix.Norms.Frobenius

namespace Matrix
namespace Henrici

variable {n : ℕ}
private abbrev M (n : ℕ) := Matrix (Fin n) (Fin n) ℂ

private lemma weight_sq (n : ℕ) :
    ∑ i : Fin n, (((n : ℝ) - 1) / 2 - i.val) ^ 2 = ((n : ℝ) ^ 3 - n) / 12 := by
  have moments (k : ℕ) : (∑ i ∈ range k, (i : ℝ)) = k * ((k : ℝ) - 1) / 2 ∧
      (∑ i ∈ range k, (i : ℝ) ^ 2) = k * ((k : ℝ) - 1) * (2 * k - 1) / 6 := by
    induction k with
    | zero => norm_num
    | succ k ih =>
      simp only [sum_range_succ, ih.1, ih.2, Nat.cast_succ]
      constructor <;> ring
  rw [Fin.sum_univ_eq_sum_range (fun i : ℕ => (((n : ℝ) - 1) / 2 - i) ^ 2)]
  simp_rw [sub_sq, sum_add_distrib, sum_sub_distrib, ← mul_sum]
  rw [(moments n).1, (moments n).2]; simp; ring

private lemma frob_energy (T : M n) : ‖T‖ ^ 2 = ∑ i, ∑ j, Complex.normSq (T i j) := by
  rw [frobenius_norm_def, ← Real.sqrt_eq_rpow]
  simp only [Real.rpow_two, Complex.sq_norm]
  exact Real.sq_sqrt (sum_nonneg fun i _ => sum_nonneg fun j _ => Complex.normSq_nonneg (T i j))

private lemma column_energy (T : M n) (i : Fin n) :
    (star T * T) i i = ↑(∑ j, Complex.normSq (T j i)) := by
  simp [Matrix.mul_apply, Matrix.star_apply, Complex.normSq_eq_conj_mul_self]

private lemma row_energy (T : M n) (i : Fin n) :
    (T * star T) i i = ↑(∑ j, Complex.normSq (T i j)) := by
  simpa [Matrix.star_apply] using column_energy (star T) i

private lemma trace_energy (T : M n) : (star T * T).trace = ↑(‖T‖ ^ 2) := by
  simp only [trace, diag_apply, column_energy, frob_energy, Complex.ofReal_sum]
  rw [Finset.sum_comm]

private noncomputable abbrev rotate (U : unitaryGroup (Fin n) ℂ) :=
  Unitary.conjStarAlgAut ℂ (M n) U

private lemma rotate_energy (U : unitaryGroup (Fin n) ℂ) (T : M n) :
    ‖rotate U T‖ ^ 2 = ‖T‖ ^ 2 := by
  apply Complex.ofReal_injective; rw [← trace_energy, ← trace_energy, ← map_star, ← map_mul]
  change (U.val * (star T * T) * star U.val).trace = _
  rw [trace_mul_cycle, mem_unitaryGroup_iff'.mp U.2, one_mul]

private lemma rotate_charpoly (U : unitaryGroup (Fin n) ℂ) (T : M n) :
    (rotate U T).charpoly = T.charpoly := by
  change (U.val * T * star U.val).charpoly = _
  rw [charpoly_mul_comm, ← mul_assoc (star U.val) U.val, mem_unitaryGroup_iff'.mp U.2, one_mul]

private lemma triangular_estimate (T : M n) (ht : T.IsUpperTriangular) :
    ‖T - diagonal T.diag‖ ^ 4 ≤ ((n : ℝ) ^ 3 - n) / 12 * ‖T * star T - star T * T‖ ^ 2 := by
  let w (i : Fin n) := ((n : ℝ) - 1) / 2 - i.val
  let e (i j : Fin n) := Complex.normSq (T i j)
  let d (i : Fin n) := (∑ j, e i j) - ∑ j, e j i
  let C := T * star T - star T * T
  have diagonal_entry (i : Fin n) : C i i = ↑(d i) := by
    simp only [C, Matrix.sub_apply, row_energy, column_energy, d, e, Complex.ofReal_sub]
  have weighted : ∑ i, w i * d i = ∑ i, ∑ j, ((j.val : ℝ) - i.val) * e i j := by
    simp only [d, mul_sub, sum_sub_distrib, mul_sum]
    rw [Finset.sum_comm (f := fun i j => w i * e j i), ← sum_sub_distrib]
    apply sum_congr rfl; intro i _
    rw [← sum_sub_distrib]; apply sum_congr rfl; intro j _; dsimp [w]; ring
  have hcost : ‖T - diagonal T.diag‖ ^ 2 ≤ ∑ i, w i * d i := by
    rw [frob_energy, weighted]
    apply sum_le_sum; intro i _; apply sum_le_sum; intro j _
    rcases lt_trichotomy i j with hij | rfl | hji
    · simp only [Matrix.sub_apply, diagonal_apply_ne _ hij.ne, sub_zero]
      have hgap : (1 : ℝ) ≤ (j.val : ℝ) - i.val := by
        have h : (i.val : ℝ) + 1 ≤ j.val := by exact_mod_cast hij
        linarith
      exact le_mul_of_one_le_left (Complex.normSq_nonneg _) hgap
    · simp [e]
    · simp [e, ht hji, hji.ne']
  have hdiag : ∑ i, d i ^ 2 ≤ ‖C‖ ^ 2 := by
    rw [frob_energy]; apply sum_le_sum; intro i _
    have hh := single_le_sum (fun j (_ : j ∈ (univ : Finset (Fin n))) =>
      Complex.normSq_nonneg (C i j)) (mem_univ i)
    rwa [diagonal_entry, Complex.normSq_ofReal, ← sq] at hh
  have hcs := sum_mul_sq_le_sq_mul_sq univ w d
  have hw : ∑ i, w i ^ 2 = ((n : ℝ) ^ 3 - n) / 12 := weight_sq n
  calc
    ‖T - diagonal T.diag‖ ^ 4 = (‖T - diagonal T.diag‖ ^ 2) ^ 2 := by ring
    _ ≤ (∑ i, w i * d i) ^ 2 := pow_le_pow_left₀ (sq_nonneg _) hcost _
    _ ≤ (∑ i, w i ^ 2) * ∑ i, d i ^ 2 := hcs
    _ ≤ _ := by rw [← hw]; exact mul_le_mul_of_nonneg_left hdiag (sum_nonneg fun _ _ => sq_nonneg _)

end Henrici

open Henrici in
/-- **Henrici's bound on the Frobenius distance to normal matrices.** For every complex matrix
$A$ of size $n$ there is a normal matrix $N$ with the same characteristic polynomial such that
$\|A-N\|_F^4\le ((n^3-n)/12)\|AA^*-A^*A\|_F^2$. The theorem does not assert that $N$ is a
nearest normal matrix.

Source: stated in T. Needham and C. Shonkwiler, *Geometric approaches to matrix normalization
and graph balancing*, Forum of Mathematics, Sigma 13 (2025), e149
(https://doi.org/10.1017/fms.2025.10105), read in arXiv:2405.06190v2, Proposition 2.1, p. 4
(https://arxiv.org/pdf/2405.06190v2#page=4), attributing the distance bound to Henrici. Their
fourth-root formula for the infimum is equivalent to the fourth-power distance bound. The
isospectral form is Henrici's Theorem 1, in P. Henrici, *Bounds for iterates, inverses, spectral
variation and fields of values of non-normal matrices*, Numer. Math. 4 (1962), 24–40 (not read;
unverified), stated as Theorem 2.5 of S. L. Lee, *A sharp upper bound for departure from
normality*, ORNL/TM-12426 (1993), §2 (not read; unverified): for a Schur form
$U^*AU=\Lambda+T$ it bounds $\|T\|_F=\|A-U\Lambda U^*\|_F$. The empty case is derived here. -/
public theorem exists_normal_henrici_bound {n : ℕ} (A : Matrix (Fin n) (Fin n) ℂ) :
    ∃ N : Matrix (Fin n) (Fin n) ℂ, IsStarNormal N ∧ N.charpoly = A.charpoly ∧
      ‖A - N‖ ^ 4 ≤ ((n : ℝ) ^ 3 - n) / 12 * ‖A * star A - star A * A‖ ^ 2 := by
  obtain ⟨U, T, ht, hA⟩ := A.exists_unitaryGroup_isUpperTriangular
  change A = rotate U T at hA
  let D := diagonal T.diag
  refine ⟨rotate U D, ?_, ?_, ?_⟩
  · have hn : star D * D = D * star D := by
      simp [D, star_eq_conjTranspose, diagonal_mul_diagonal, mul_comm]
    constructor; change star (rotate U D) * rotate U D = rotate U D * star (rotate U D)
    simp only [← map_star, ← map_mul, hn]
  · rw [hA, rotate_charpoly, rotate_charpoly, charpoly_diagonal, T.charpoly_of_isUpperTriangular ht]
    rfl
  · rw [hA, ← map_sub, ← map_star, ← map_mul, ← map_mul, ← map_sub, rotate_energy,
      show ‖rotate U (T - D)‖ ^ 4 = (‖rotate U (T - D)‖ ^ 2) ^ 2 by ring, rotate_energy]
    convert triangular_estimate T ht using 1; ring

end Matrix
