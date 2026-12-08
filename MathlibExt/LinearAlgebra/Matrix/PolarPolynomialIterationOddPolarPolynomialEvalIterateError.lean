/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Mathlib.Analysis.CStarAlgebra.Matrix
public import MathlibExt.LinearAlgebra.Matrix.Factorizations.Polar
public import MathlibExt.LinearAlgebra.Matrix.PolarPolynomialIteration
import Mathlib.Tactic.Ring

/-!
# Spectral error of odd polar iterations on a compact SVD

On a positive-rank compact SVD, the spectral error after finitely many odd steps is the
largest of the scalar errors. The diagonal iterate itself is given by
`oddPolarPolynomialEval_iterate_factorization`, which also applies to signed diagonal data.

See Amsel, Persson, Musco and Gower, *The Polar Express*, arXiv:2505.16932v5, §2 for the
reduction to singular values, and equations (3)–(6) and Appendix E for the worst-case spectral
reduction.
-/

namespace Matrix

open Function Polynomial Set

open scoped Matrix.Norms.L2Operator in
/-- Left multiplication by a matrix with orthonormal columns preserves the spectral norm. -/
private lemma norm_mul_of_orthonormal_columns {m n r : ℕ}
    (W : Matrix (Fin m) (Fin r) ℝ) (A : Matrix (Fin r) (Fin n) ℝ)
    (hW : Wᵀ * W = 1) : ‖W * A‖ = ‖A‖ := by
  have hWstar : Wᴴ * W = 1 := by
    rwa [conjTranspose_eq_transpose_of_trivial]
  have hgram : (W * A)ᴴ * (W * A) = Aᴴ * A := by
    rw [conjTranspose_mul]
    calc Aᴴ * Wᴴ * (W * A) = Aᴴ * (Wᴴ * W) * A := by simp only [Matrix.mul_assoc]
      _ = Aᴴ * A := by rw [hWstar, Matrix.mul_one]
  have hnorm : ‖W * A‖ * ‖W * A‖ = ‖A‖ * ‖A‖ := by
    rw [← l2_opNorm_conjTranspose_mul_self, ← l2_opNorm_conjTranspose_mul_self, hgram]
  have h2 : ‖W * A‖ ^ 2 = ‖A‖ ^ 2 := by
    rw [pow_two, pow_two]
    exact hnorm
  exact (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp h2

open scoped Matrix.Norms.L2Operator in
/-- The spectral norm of a thin factorization with orthonormal columns on both sides is the
largest absolute diagonal entry. -/
private lemma norm_compact_diagonal {m n r : ℕ}
    (U : Matrix (Fin m) (Fin r) ℝ) (V : Matrix (Fin n) (Fin r) ℝ)
    (d : Fin r → ℝ) (hU : Uᵀ * U = 1) (hV : Vᵀ * V = 1) :
    ‖U * diagonal d * Vᵀ‖ = ‖d‖ := by
  have hconj : (diagonal d * Vᵀ)ᴴ = V * diagonal d := by
    rw [conjTranspose_mul, conjTranspose_eq_transpose_of_trivial,
      conjTranspose_eq_transpose_of_trivial, transpose_transpose, diagonal_transpose]
  calc ‖U * diagonal d * Vᵀ‖ = ‖diagonal d * Vᵀ‖ := by
        rw [Matrix.mul_assoc]
        exact norm_mul_of_orthonormal_columns U _ hU
    _ = ‖(diagonal d * Vᵀ)ᴴ‖ := (l2_opNorm_conjTranspose _).symm
    _ = ‖V * diagonal d‖ := by rw [hconj]
    _ = ‖diagonal d‖ := norm_mul_of_orthonormal_columns V _ hV
    _ = ‖d‖ := l2_opNorm_diagonal d

/-- On a nonempty finite index, the sup norm of a real vector is the greatest of the absolute
entries. -/
private lemma isGreatest_range_abs {r : ℕ} (e : Fin r → ℝ) (hr : 0 < r) :
    IsGreatest (range fun i => |e i|) ‖e‖ := by
  have hne : (Finset.univ : Finset (Fin r)).Nonempty :=
    Finset.univ_nonempty_iff.mpr ⟨⟨0, hr⟩⟩
  obtain ⟨i, -, hi⟩ := Finset.exists_max_image Finset.univ (fun i => ‖e i‖) hne
  have hle : ‖e‖ ≤ ‖e i‖ :=
    (pi_norm_le_iff_of_nonneg (norm_nonneg _)).mpr fun j => hi j (Finset.mem_univ j)
  have heq : ‖e‖ = ‖e i‖ := le_antisymm hle (norm_le_pi_norm _ _)
  constructor
  · refine ⟨i, ?_⟩
    change |e i| = ‖e‖
    rw [← Real.norm_eq_abs]
    exact heq.symm
  · intro y hy
    obtain ⟨j, rfl⟩ := hy
    simpa [Real.norm_eq_abs, heq] using hi j (Finset.mem_univ j)

open scoped Matrix.Norms.L2Operator in
/-- On a positive-rank compact SVD, the spectral error after finitely many odd steps is the
largest of the scalar errors. The diagonal iterate itself is given by
`oddPolarPolynomialEval_iterate_factorization`, which also applies to signed diagonal data. -/
public theorem oddPolarPolynomialEval_iterate_error {m n r : ℕ} (q : Polynomial ℝ) (k : ℕ)
    (X : Matrix (Fin m) (Fin n) ℝ) (U : Matrix (Fin m) (Fin r) ℝ)
    (V : Matrix (Fin n) (Fin r) ℝ) (s : Fin r → ℝ) (hU : Uᵀ * U = 1) (hV : Vᵀ * V = 1)
    (hX : X = U * diagonal s * Vᵀ) (hs : ∀ i, 0 < s i) (hr : 0 < r) :
    let Y := (oddPolarPolynomialEval q)^[k] X
    let sₖ := fun i => (oddPolarScalarEval q)^[k] (s i)
    IsGreatest (range fun i => |1 - sₖ i|) ‖X.polarFactor - Y‖ := by
  subst hX
  have hY : (oddPolarPolynomialEval q)^[k] (U * diagonal s * Vᵀ)
      = U * diagonal (fun i => (oddPolarScalarEval q)^[k] (s i)) * Vᵀ :=
    oddPolarPolynomialEval_iterate_factorization q U V s hU hV k
  have hP : (U * diagonal s * Vᵀ).polarFactor = U * Vᵀ := by
    let X := U * diagonal s * Vᵀ
    have hX : X = U * diagonal s * Vᵀ := rfl
    let h := MathlibExt.LinearAlgebra.Matrix.RealSVDWanted.real_singular_value_decomposition m n X
    let A := h.choose
    let B := h.choose_spec.choose
    let σ := h.choose_spec.choose_spec.choose
    let D : Matrix (Fin m) (Fin n) ℝ := of fun i j => if i.val = j.val then σ j else 0
    have hspec : (∀ j, 0 ≤ σ j) ∧ (∀ j, m ≤ j.val → σ j = 0) ∧
        A ∈ orthogonalGroup (Fin m) ℝ ∧ B ∈ orthogonalGroup (Fin n) ℝ ∧
        X = A * D * Bᵀ := h.choose_spec.choose_spec.choose_spec
    obtain ⟨hσ, hzero, hA, hB, hdecomp⟩ := hspec
    have hAtA := (mem_orthogonalGroup_iff' (Fin m) ℝ).mp hA
    have hBtB := (mem_orthogonalGroup_iff' (Fin n) ℝ).mp hB
    have hBBt := (mem_orthogonalGroup_iff (Fin n) ℝ).mp hB
    have hD : Dᵀ * D = diagonal (fun j => σ j ^ 2) := by
      ext i j
      simp only [D, Matrix.mul_apply, transpose_apply, of_apply, diagonal_apply]
      by_cases hij : i = j
      · subst j
        by_cases hi : i.val < m
        · rw [Finset.sum_eq_single (⟨i.val, hi⟩ : Fin m)]
          · simp [pow_two]
          · intro k _ hk
            have hki : k.val ≠ i.val := fun he => hk (Fin.ext he)
            simp [hki]
          · simp
        · have hki (k : Fin m) : k.val ≠ i.val := fun he => hi (he ▸ k.isLt)
          simp [hki, hzero i (Nat.le_of_not_gt hi)]
      · have hv : i.val ≠ j.val := fun he => hij (Fin.ext he)
        rw [ite_eq_right hij]
        apply Finset.sum_eq_zero
        intro k _
        by_cases hki : k.val = i.val
        · simp [hki, hv]
        · simp [hki]
    have hgram : Xᵀ * X = B * diagonal (fun j => σ j ^ 2) * Bᵀ := by
      rw [hdecomp, transpose_mul, transpose_mul, transpose_transpose]
      simp only [Matrix.mul_assoc, ← Matrix.mul_assoc Aᵀ A, hAtA, Matrix.one_mul]
      rw [← Matrix.mul_assoc Dᵀ D, hD]
    have hcompact : Xᵀ * X = V * diagonal (fun i => s i ^ 2) * Vᵀ := by
      rw [hX, transpose_mul, transpose_mul, transpose_transpose, diagonal_transpose]
      simp only [Matrix.mul_assoc, ← Matrix.mul_assoc Uᵀ U, hU, Matrix.one_mul]
      rw [← Matrix.mul_assoc (diagonal s) (diagonal s), diagonal_mul_diagonal]
      simp only [pow_two]
    have hsquares : diagonal (fun i => s i ^ 2) * (Vᵀ * B) =
        (Vᵀ * B) * diagonal (fun j => σ j ^ 2) := by
      calc
        _ = Vᵀ * (Xᵀ * X) * B := by
          rw [hcompact]
          simp only [Matrix.mul_assoc, ← Matrix.mul_assoc Vᵀ V, hV, Matrix.one_mul]
        _ = _ := by
          rw [hgram]
          simp only [Matrix.mul_assoc, hBtB, Matrix.mul_one]
    have hcancel : diagonal s * (Vᵀ * B) * diagonal (fun j => (σ j)⁻¹) = Vᵀ * B := by
      ext i j
      have hij := congr(($hsquares) i j)
      simp only [diagonal_mul, mul_diagonal] at hij ⊢
      by_cases hz : (Vᵀ * B) i j = 0
      · simp [hz]
      have heq : s i = σ j :=
        (sq_eq_sq₀ (hs i).le (hσ j)).mp
          (mul_right_cancel₀ hz (hij.trans (mul_comm _ _)))
      rw [← heq]
      calc
        s i * (Vᵀ * B) i j * (s i)⁻¹ = (s i * (s i)⁻¹) * (Vᵀ * B) i j := by ring
        _ = (Vᵀ * B) i j := by rw [mul_inv_cancel₀ (hs i).ne', one_mul]
    have hmask : D * diagonal (fun j => (σ j)⁻¹) =
        (of fun (i : Fin m) (j : Fin n) =>
          if i.val = j.val then (if 0 < σ j then 1 else 0) else 0) := by
      ext i j
      rw [mul_diagonal]
      by_cases hij : i.val = j.val
      · by_cases hj : 0 < σ j
        · simp [D, hij, hj, hj.ne']
        · have hz : σ j = 0 := le_antisymm (le_of_not_gt hj) (hσ j)
          simp [D, hij, hz]
      · simp [D, hij]
    change A * (of fun (i : Fin m) (j : Fin n) =>
          if i.val = j.val then (if 0 < σ j then 1 else 0) else 0) * Bᵀ = _
    calc
      _ = X * B * diagonal (fun j => (σ j)⁻¹) * Bᵀ := by
        rw [hdecomp, ← hmask]
        simp only [Matrix.mul_assoc, hBtB, Matrix.one_mul]
      _ = U * (diagonal s * (Vᵀ * B) * diagonal (fun j => (σ j)⁻¹)) * Bᵀ := by
        rw [hX]
        simp only [Matrix.mul_assoc]
      _ = U * (Vᵀ * B) * Bᵀ := by rw [hcancel]
      _ = U * Vᵀ := by simp only [Matrix.mul_assoc, hBBt, Matrix.mul_one]
  have hUV : U * Vᵀ = U * diagonal (fun _ : Fin r => (1 : ℝ)) * Vᵀ := by
    rw [diagonal_one, Matrix.mul_one]
  have hdiff : (U * diagonal s * Vᵀ).polarFactor
        - (oddPolarPolynomialEval q)^[k] (U * diagonal s * Vᵀ)
      = U * diagonal (fun i => 1 - (oddPolarScalarEval q)^[k] (s i)) * Vᵀ := by
    rw [hP, hY, hUV, ← Matrix.sub_mul, ← Matrix.mul_sub, diagonal_sub]
  change IsGreatest (range fun i => |1 - (oddPolarScalarEval q)^[k] (s i)|)
    ‖(U * diagonal s * Vᵀ).polarFactor - (oddPolarPolynomialEval q)^[k] (U * diagonal s * Vᵀ)‖
  rw [hdiff, norm_compact_diagonal U V _ hU hV]
  exact isGreatest_range_abs _ hr

end Matrix
