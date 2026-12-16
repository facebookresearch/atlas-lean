/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Analysis.Matrix.PosDef
public import Mathlib.Analysis.SpecialFunctions.Pow.Real

/-!
# A determinant bound by the Frobenius norm

For an `n × n` complex matrix with positive dimension `n > 0`,
`|det A| ≤ (‖A‖_F / √n) ^ n`, where `‖A‖_F² = ∑ |A i j|²` (AM–GM applied
to the eigenvalues of `Aᴴ A`).

## Main declarations

* `Matrix.norm_det_le_sqrt_inv_card_mul_sum_norm_sq_pow`
-/

@[expose] public section

open Matrix BigOperators Finset Real RCLike

private lemma star_mul_self_eq_norm_sq (z : ℂ) : star z * z = ↑(‖z‖ ^ 2 : ℝ) := by
  have h : z * star z = ↑(‖z‖ ^ 2 : ℝ) := by
    rw [← normSq_eq_def']
    exact_mod_cast Complex.mul_conj z
  rw [mul_comm] at h; exact h

private lemma det_conjTr_mul_self_eq {n : ℕ} [DecidableEq (Fin n)]
    (A : Matrix (Fin n) (Fin n) ℂ) :
    (Aᴴ * A).det = ↑(‖A.det‖ ^ 2 : ℝ) := by
  rw [det_mul, det_conjTranspose, star_mul_self_eq_norm_sq]

private lemma trace_conjTr_mul_self_eq {n : ℕ} (A : Matrix (Fin n) (Fin n) ℂ) :
    (Aᴴ * A).trace = ↑(∑ i : Fin n, ∑ j : Fin n, ‖A j i‖ ^ 2 : ℝ) := by
  simp only [trace, Matrix.diag]
  push_cast
  congr 1 with i
  simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, star_def]
  congr 1 with j
  rw [← Complex.normSq_eq_conj_mul_self, Complex.normSq_eq_norm_sq]
  push_cast; ring

private lemma rpow_inv_mul_cancel (x : ℝ) (hx : 0 ≤ x) {n : ℕ} (hn : 0 < n) :
    (x ^ ((1 : ℝ) / (n : ℝ))) ^ n = x := by
  have hn' : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.pos_iff_ne_zero.mp hn)
  rw [← rpow_natCast (x ^ ((1 : ℝ) / (n : ℝ))) n, ← rpow_mul hx]
  simp [hn']

private lemma prod_le_div_pow {n : ℕ} (hn : 0 < n) (f : Fin n → ℝ) (hf : ∀ i, 0 ≤ f i) :
    ∏ i : Fin n, f i ≤ ((∑ i : Fin n, f i) / ↑n) ^ n := by
  have hn' : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.pos_iff_ne_zero.mp hn)
  have hS_nn : (0 : ℝ) ≤ (∑ i : Fin n, f i) / ↑n :=
    div_nonneg (Finset.sum_nonneg fun i _ => hf i) (Nat.cast_nonneg n)
  have hP_nn : (0 : ℝ) ≤ ∏ i : Fin n, f i :=
    Finset.prod_nonneg fun i _ => hf i
  have hw' : ∑ _i : Fin n, (1 : ℝ) / (↑n : ℝ) = 1 := by
    rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]; field_simp
  have hamgm := Real.geom_mean_le_arith_mean_weighted (Finset.univ : Finset (Fin n))
    (fun _ => (1 : ℝ) / ↑n) f (fun _ _ => by positivity) hw' (fun i _ => hf i)
  simp only [one_div] at hamgm
  have hamgm' : ∏ i : Fin n, f i ^ ((↑n : ℝ)⁻¹) ≤ (∑ i : Fin n, f i) / ↑n := by
    have : (∑ x : Fin n, (↑n : ℝ)⁻¹ * f x) = (∑ x : Fin n, f x) / ↑n := by
      rw [div_eq_mul_inv, ← Finset.mul_sum]; ring
    rw [this] at hamgm; exact hamgm
  have hg_nn : (0 : ℝ) ≤ ∏ i : Fin n, f i ^ ((↑n : ℝ)⁻¹) :=
    Finset.prod_nonneg fun i _ => rpow_nonneg (hf i) _
  have hpow := pow_le_pow_left₀ hg_nn hamgm' n
  have hlhs : (∏ i : Fin n, f i ^ ((↑n : ℝ)⁻¹)) ^ n = ∏ i : Fin n, f i := by
    have key : ∀ i : Fin n, (f i ^ ((↑n : ℝ)⁻¹)) ^ (n : ℕ) = f i := fun i => by
      rw [← rpow_natCast (f i ^ ((↑n : ℝ)⁻¹)) n, ← rpow_mul (hf i),
          inv_mul_cancel₀ hn', rpow_one]
    rw [← Finset.prod_pow Finset.univ n (fun i => f i ^ ((↑n : ℝ)⁻¹))]
    congr 1; ext i; exact key i
  rw [hlhs] at hpow; exact hpow

namespace Matrix

/-- For `n > 0` and `A : Matrix (Fin n) (Fin n) ℂ`, `‖det A‖ ≤ (√((1/n) ∑ i j ‖A i j‖²)) ^ n`. -/
theorem norm_det_le_sqrt_inv_card_mul_sum_norm_sq_pow {n : ℕ} (hn : 0 < n)
    (A : Matrix (Fin n) (Fin n) ℂ) :
    ‖A.det‖ ≤
      (Real.sqrt ((1 / (↑n : ℝ)) *
        ∑ i : Fin n, ∑ j : Fin n, ‖A i j‖ ^ 2)) ^ n := by
  have hn' : (n : ℝ) > 0 := Nat.cast_pos.mpr hn
  have hH := isHermitian_conjTranspose_mul_self A
  have heig_nn : ∀ i, 0 ≤ hH.eigenvalues i := fun i =>
    eigenvalues_conjTranspose_mul_self_nonneg A i
  have hdet_eig : (Aᴴ * A).det = ∏ i : Fin n, (↑(hH.eigenvalues i) : ℂ) :=
    hH.det_eq_prod_eigenvalues
  have hdet_norm : (Aᴴ * A).det = ↑(‖A.det‖ ^ 2 : ℝ) := det_conjTr_mul_self_eq A
  have htrace_eig : (Aᴴ * A).trace = ∑ i : Fin n, (↑(hH.eigenvalues i) : ℂ) :=
    hH.trace_eq_sum_eigenvalues
  have htrace_norm : (Aᴴ * A).trace = ↑(∑ i : Fin n, ∑ j : Fin n, ‖A j i‖ ^ 2 : ℝ) :=
    trace_conjTr_mul_self_eq A
  have hprod_eq : ∏ i : Fin n, hH.eigenvalues i = ‖A.det‖ ^ 2 := by
    have h1 : (↑(∏ i : Fin n, hH.eigenvalues i) : ℂ) =
        ∏ i : Fin n, (↑(hH.eigenvalues i) : ℂ) := by push_cast; ring
    have h2 : (↑(∏ i : Fin n, hH.eigenvalues i) : ℂ) = ↑(‖A.det‖ ^ 2 : ℝ) := by
      rw [h1, ← hdet_eig, hdet_norm]
    exact_mod_cast h2
  have hsum_eq : ∑ i : Fin n, hH.eigenvalues i = ∑ i : Fin n, ∑ j : Fin n, ‖A j i‖ ^ 2 := by
    have h1 : (↑(∑ i : Fin n, hH.eigenvalues i) : ℂ) =
        ∑ i : Fin n, (↑(hH.eigenvalues i) : ℂ) := by push_cast; ring
    have h2 : (↑(∑ i : Fin n, hH.eigenvalues i) : ℂ) =
        ↑(∑ i : Fin n, ∑ j : Fin n, ‖A j i‖ ^ 2 : ℝ) := by
      rw [h1, ← htrace_eig, htrace_norm]
    exact_mod_cast h2
  have hS_swap : ∑ i : Fin n, ∑ j : Fin n, ‖A j i‖ ^ 2 =
      ∑ i : Fin n, ∑ j : Fin n, ‖A i j‖ ^ 2 := Finset.sum_comm
  set S := ∑ i : Fin n, ∑ j : Fin n, ‖A i j‖ ^ 2
  have hS_nn : (0 : ℝ) ≤ S := Finset.sum_nonneg fun i _ =>
    Finset.sum_nonneg fun j _ => by positivity
  have hamgm : ∏ i : Fin n, hH.eigenvalues i ≤ ((∑ i : Fin n, hH.eigenvalues i) / ↑n) ^ n :=
    prod_le_div_pow hn _ heig_nn
  have h_norm_sq_le : ‖A.det‖ ^ 2 ≤ (S / ↑n) ^ n := by
    calc ‖A.det‖ ^ 2 = ∏ i : Fin n, hH.eigenvalues i := hprod_eq.symm
    _ ≤ ((∑ i : Fin n, hH.eigenvalues i) / ↑n) ^ n := hamgm
    _ = ((∑ i : Fin n, ∑ j : Fin n, ‖A j i‖ ^ 2) / ↑n) ^ n := by rw [hsum_eq]
    _ = (S / ↑n) ^ n := by rw [hS_swap]
  have hsqrt_eq : Real.sqrt (1 / ↑n * S) = Real.sqrt (S / ↑n) := by ring_nf
  rw [hsqrt_eq]
  have hsqrt_nn : 0 ≤ Real.sqrt (S / ↑n) := Real.sqrt_nonneg _
  have hnorm_nn : (0 : ℝ) ≤ ‖A.det‖ := norm_nonneg _
  have hrhs_nn : (0 : ℝ) ≤ (Real.sqrt (S / ↑n)) ^ n := pow_nonneg hsqrt_nn _
  have hsqrt_sq_eq : ((Real.sqrt (S / ↑n)) ^ n) ^ 2 = (S / ↑n) ^ n := by
    rw [← pow_mul, Nat.mul_comm, pow_mul, sq_sqrt (div_nonneg hS_nn hn'.le)]
  suffices h : ‖A.det‖ ^ 2 ≤ ((Real.sqrt (S / ↑n)) ^ n) ^ 2 by
    exact (pow_le_pow_iff_left₀ hnorm_nn hrhs_nn two_ne_zero).mp h
  rw [hsqrt_sq_eq]
  exact h_norm_sq_le

end Matrix
