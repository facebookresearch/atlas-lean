/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Analysis.Matrix.Normed
public import Mathlib.Analysis.Complex.Norm
public import Mathlib.LinearAlgebra.Matrix.Charpoly.Basic
public import Mathlib.Algebra.Polynomial.Roots
import MathlibExt.LinearAlgebra.Matrix.Factorizations.Schur
import MathlibExt.Analysis.Matrix.NormalSpectralTheorem
import MathlibExt.Analysis.Matrix.TraceEigenvalues
import Mathlib.Tactic.Linarith

/-!
# Sun's spectral matching bound

Work in a Schur basis of the possibly defective matrix. For the normal matrix in this basis,
the squared moduli of each row and corresponding column have the same sum. Weighting this
balance by the coordinate index controls the error of discarding the strictly upper entries of
the Schur form. A doubly stochastic assignment then gives the required eigenvalue matching.
-/

open scoped Matrix.Norms.Frobenius
open Finset

namespace Matrix
namespace Sun

variable {n : ℕ}
private abbrev M (n : ℕ) := Matrix (Fin n) (Fin n) ℂ

private lemma column_energy (A : M n) (i : Fin n) :
    (star A * A) i i = ↑(∑ j, Complex.normSq (A j i)) := by
  simp [Matrix.mul_apply, Matrix.star_apply, Complex.normSq_eq_conj_mul_self]

private lemma row_energy (A : M n) (i : Fin n) :
    (A * star A) i i = ↑(∑ j, Complex.normSq (A i j)) := by
  simpa [Matrix.star_apply] using column_energy (star A) i

-- Normality gives equality of the row and column energies at each index. Summation with
-- the index as weight is the cancellation that supplies the dimension factor below.
private lemma weighted_balance (A : M n) (hA : IsStarNormal A) :
    ∑ i, ∑ j, ((j.val : ℝ) - i.val) * Complex.normSq (A i j) = 0 := by
  have h (i : Fin n) : ∑ j, Complex.normSq (A j i) = ∑ j, Complex.normSq (A i j) :=
    Complex.ofReal_injective <| (column_energy A i).symm.trans <|
      (congrArg (fun N : M n => N i i) hA.star_comm_self.eq).trans (row_energy A i)
  simp only [sub_mul, Finset.sum_sub_distrib, sub_eq_zero]
  rw [Finset.sum_comm]
  simp_rw [← Finset.mul_sum, h]

private lemma frob_energy (A : M n) : ‖A‖ ^ 2 = ∑ i, ∑ j, Complex.normSq (A i j) := by
  rw [frobenius_norm_def, ← Real.sqrt_eq_rpow]
  simp only [Real.rpow_two, Complex.sq_norm]
  exact Real.sq_sqrt (sum_nonneg fun i _ => sum_nonneg fun j _ => Complex.normSq_nonneg (A i j))

private lemma schur_error (A T : M n) (hA : IsStarNormal A) (hT : T.IsUpperTriangular) :
    ‖A - diagonal T.diag‖ ^ 2 ≤ n * ‖A - T‖ ^ 2 := by
  have entry (i j : Fin n) : Complex.normSq ((A - diagonal T.diag) i j) ≤
      n * Complex.normSq ((A - T) i j) + ((j.val : ℝ) - i.val) * Complex.normSq (A i j) := by
    simp only [Matrix.sub_apply, Matrix.diagonal_apply, Matrix.diag_apply]
    rcases lt_trichotomy i j with hij | rfl | hji
    · rw [ite_eq_right hij.ne, sub_zero]
      have gap : (i.val : ℝ) + 1 ≤ j.val := by exact_mod_cast hij
      have h := mul_nonneg (show 0 ≤ (j.val : ℝ) - i.val - 1 by linarith)
        (Complex.normSq_nonneg (A i j))
      nlinarith [mul_nonneg (Nat.cast_nonneg (α := ℝ) n) (Complex.normSq_nonneg (A i j - T i j))]
    · simp only [sub_self, zero_mul, add_zero]
      have hn : (1 : ℝ) ≤ n := by exact_mod_cast (Nat.zero_lt_of_lt i.isLt)
      exact le_mul_of_one_le_left (Complex.normSq_nonneg _) hn
    · rw [ite_eq_right hji.ne', hT hji, sub_zero]
      have hi : (i.val : ℝ) + 1 ≤ n := by exact_mod_cast i.isLt
      have hj : 0 ≤ (j.val : ℝ) := by positivity
      nlinarith [mul_nonneg (show 0 ≤ (n : ℝ) + j.val - i.val - 1 by linarith)
        (Complex.normSq_nonneg (A i j))]
  have h := sum_le_sum (s := univ) fun i _ => sum_le_sum (s := univ) fun j _ => entry i j
  simpa only [frob_energy, Finset.sum_add_distrib, ← Finset.mul_sum, weighted_balance A hA,
    add_zero] using h

private lemma cancel_pair {U V : M n} (h : U * V = 1) (B : M n) : U * (V * B) = B := by
  rw [← mul_assoc, h, one_mul]

private lemma trace_energy (A : M n) : (star A * A).trace = ↑(‖A‖ ^ 2) := by
  simp only [trace, diag_apply, column_energy, frob_energy, Complex.ofReal_sum]
  rw [Finset.sum_comm]

private lemma frob_unitary (A U V : M n) (hu : U ∈ unitaryGroup (Fin n) ℂ)
    (hv : V ∈ unitaryGroup (Fin n) ℂ) : ‖star U * A * V‖ ^ 2 = ‖A‖ ^ 2 := by
  apply Complex.ofReal_injective
  rw [← trace_energy, ← trace_energy]
  have he : star (star U * A * V) * (star U * A * V) = star V * (star A * A) * V := by
    simp only [star_mul, star_star, mul_assoc, cancel_pair (mem_unitaryGroup_iff.mp hu)]
  rw [he, trace_mul_cycle, mem_unitaryGroup_iff.mp hv, one_mul]

private lemma unitary_weights (U : M n) (h : U ∈ unitaryGroup (Fin n) ℂ) :
    (Matrix.of fun i j => Complex.normSq (U i j)) ∈ doublyStochastic ℝ (Fin n) := by
  rw [mem_doublyStochastic_iff_sum]
  refine ⟨fun _ _ => Complex.normSq_nonneg _, ?_, ?_⟩
  · intro i
    have hr := row_energy U i
    rw [mem_unitaryGroup_iff.mp h] at hr
    exact Complex.ofReal_injective (by simpa using hr.symm)
  · intro j
    have hc := column_energy U j
    rw [mem_unitaryGroup_iff'.mp h] at hc
    exact Complex.ofReal_injective (by simpa using hc.symm)

private lemma diagonal_assignment (A U : M n) (a b : Fin n → ℂ)
    (hu : U ∈ unitaryGroup (Fin n) ℂ) (hd : star U * A * U = diagonal a) :
    ∃ π : Equiv.Perm (Fin n), ∑ i, ‖a i - b (π i)‖ ^ 2 ≤ ‖A - diagonal b‖ ^ 2 := by
  let W := star U
  have hU := mem_unitaryGroup_iff.mp hu
  have hentry (i j : Fin n) : (W * (A - diagonal b)) i j = (a i - b j) * W i j := by
    have he : W * A = diagonal a * W := by rw [← hd]; simp only [W, mul_assoc, hU, mul_one]
    rw [mul_sub, he, Matrix.sub_apply, diagonal_mul, mul_diagonal]; ring
  have hcost : ∑ i, ∑ j, ‖a i - b j‖ ^ 2 * Complex.normSq (W i j) = ‖A - diagonal b‖ ^ 2 := by
    have hf := frob_unitary (A - diagonal b) U 1 hu (one_mem _)
    rw [Matrix.mul_one] at hf
    rw [← hf, frob_energy]
    exact sum_congr rfl fun i _ => sum_congr rfl fun j _ => by
      rw [show (star U * (A - diagonal b)) i j = _ from hentry i j, Complex.normSq_mul,
        Complex.sq_norm]
  obtain ⟨π, hp⟩ := MetaMathlibExt.exists_perm_sum_le_of_mem_doublyStochastic
    (unitary_weights W (Unitary.star_mem hu)) (fun i j => ‖a i - b j‖ ^ 2)
  exact ⟨π, hp.trans_eq hcost⟩

private lemma match_labels (a b : Fin n → ℂ) (h : univ.val.map a = univ.val.map b) :
    ∃ π : Equiv.Perm (Fin n), ∀ i, b (π i) = a i := by
  classical
  have hc (z : ℂ) : Fintype.card {i // a i = z} = Fintype.card {i // b i = z} := by
    have he := congrArg (Multiset.count z) h
    simp only [Fintype.card_subtype, Multiset.count_map, ← filter_val, ← card_def] at *
    simpa only [eq_comm] using he
  let e (z : ℂ) := Fintype.equivOfCardEq (hc z)
  exact ⟨Equiv.ofFiberEquiv e, Equiv.ofFiberEquiv_map e⟩

private lemma roots_diag_of_triangular (T : M n) (ht : T.IsUpperTriangular) :
    T.charpoly.roots = univ.val.map T.diag := by
  change T.charpoly.roots = univ.val.map (fun i => T i i)
  rw [T.charpoly_of_isUpperTriangular ht, Polynomial.roots_prod _ _
    (by simp [prod_ne_zero_iff, Polynomial.X_sub_C_ne_zero])]
  simp

private lemma charpoly_rotate (U A : M n) (h : U ∈ unitaryGroup (Fin n) ℂ) :
    (star U * A * U).charpoly = A.charpoly := by
  rw [charpoly_mul_comm, ← mul_assoc U (star U), mem_unitaryGroup_iff.mp h, one_mul]

end Sun

open Sun in
/-- **Sun's spectral matching bound for a perturbed normal matrix.** Let $A$ be a normal complex
matrix of size $n$ and $B$ any complex matrix of the same size. Given any enumerations $a_i,b_i$
of their eigenvalues with algebraic multiplicity, some permutation $\pi$ satisfies
$\sum_i |a_i-b_{\pi(i)}|^2\le n\|A-B\|_F^2$, where the norm is Frobenius. No normality or
diagonalizability of $B$ is required.

Source: stated in X. Xu and C.-S. Zhang, *New perturbation bounds for the spectrum of a normal
matrix*, J. Math. Anal. Appl. 455 (2017), 1937–1955 (https://doi.org/10.1016/j.jmaa.2017.06.051),
read in arXiv:1612.05759v2, §1, p. 2, (1.3)–(1.4) (https://arxiv.org/pdf/1612.05759v2#page=2),
attributing (1.4) to Sun. The reference treats a nonnormal perturbation target in (1.4) and both
normal matrices immediately above it. Squaring the bound and including empty size are derived
here. -/
public theorem sun_spectral_matching {n : ℕ} (A B : Matrix (Fin n) (Fin n) ℂ)
    (hA : IsStarNormal A) (a b : Fin n → ℂ) (ha : univ.val.map a = A.charpoly.roots)
    (hb : univ.val.map b = B.charpoly.roots) :
    ∃ π : Equiv.Perm (Fin n), ∑ i, ‖a i - b (π i)‖ ^ 2 ≤ n * ‖A - B‖ ^ 2 := by
  obtain ⟨V, T, ht, hB⟩ := B.exists_unitaryGroup_isUpperTriangular
  let N := star V.val * A * V.val
  have hV := mem_unitaryGroup_iff.mp V.2
  have hV' := mem_unitaryGroup_iff'.mp V.2
  have hN : IsStarNormal N := by
    constructor
    change star N * N = N * star N
    simp only [N, star_mul, star_star, mul_assoc, cancel_pair hV]
    rw [← mul_assoc (star A) A, hA.star_comm_self.eq, mul_assoc]
  have hT : star V.val * B * V.val = T := by
    rw [hB]; simp only [mul_assoc, cancel_pair hV', hV', mul_one]
  have he : ‖N - T‖ ^ 2 = ‖A - B‖ ^ 2 := by
    rw [← hT, show N = _ from rfl, ← Matrix.sub_mul, ← Matrix.mul_sub]
    exact frob_unitary _ _ _ V.2 V.2
  obtain ⟨U, hu, d, hd⟩ := exists_unitary_diagonal_of_isStarNormal hN
  obtain ⟨τ, hτ⟩ := diagonal_assignment N U d T.diag hu hd
  have hτ' := hτ.trans (schur_error N T hN ht)
  rw [he] at hτ'
  have hdroots : N.charpoly.roots = univ.val.map d := by
    rw [← charpoly_rotate U N hu, hd, charpoly_diagonal, Polynomial.roots_prod _ _
      (by simp [prod_ne_zero_iff, Polynomial.X_sub_C_ne_zero])]; simp
  obtain ⟨l, hl⟩ := match_labels a d (ha.trans (by
    rw [← charpoly_rotate V.val A V.2]; exact hdroots))
  obtain ⟨r, hr⟩ := match_labels T.diag b (by
    rw [← roots_diag_of_triangular T ht, ← hT, charpoly_rotate V.val B V.2, hb])
  refine ⟨(l.trans τ).trans r, ?_⟩
  simp only [Equiv.trans_apply, hr, ← hl]
  exact (Equiv.sum_comp l (fun i => ‖d i - T.diag (τ i)‖ ^ 2)).trans_le hτ'

end Matrix
