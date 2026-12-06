/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Mathlib.Analysis.Matrix.Normed
public import MathlibExt.LinearAlgebra.Matrix.Factorizations.Polar
public import MathlibExt.LinearAlgebra.Matrix.PolarPolynomialIteration
import Mathlib.Topology.Order.MonotoneConvergence
import Mathlib.Tactic.Positivity


/-!
# Frobenius-normalized Newton–Schulz convergence

A nonzero real rectangular matrix with a positive compact singular value decomposition has
normalized singular values in $(0,1]$. Frobenius normalization preserves its canonical polar
factor, and the cubic Newton–Schulz iterates converge to that factor. The proof uses monotone
scalar convergence and the chosen full singular value decomposition defining `Matrix.polarFactor`.

See Amsel, Persson, Musco and Gower, *The Polar Express*, arXiv:2505.16932v5, §2 for the Gram-power
formula and the reduction to singular values. See Bernstein and Newhouse,
*Old Optimizer, New Norm*, arXiv:2409.20325v2, Appendix A, equations (36)–(37), for
Newton–Schulz and its convergence interval.
-/

namespace Matrix

open Filter Function Set
open scoped Topology

open scoped Matrix.Norms.Frobenius in
private theorem norm_sq_trace {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℝ) :
    ‖A‖ ^ 2 = (Aᵀ * A).trace := by
  rw [frobenius_norm_def, ← Real.sqrt_eq_rpow, Real.sq_sqrt (by positivity)]
  simp only [Real.rpow_two, Real.norm_eq_abs, sq_abs, Matrix.trace, Matrix.diag,
    Matrix.mul_apply, Matrix.transpose_apply]
  rw [Finset.sum_comm]
  simp only [pow_two]

open scoped Matrix.Norms.Frobenius in
private theorem norm_left_orthonormal {m n r : ℕ}
    (U : Matrix (Fin m) (Fin r) ℝ) (A : Matrix (Fin r) (Fin n) ℝ)
    (hU : Uᵀ * U = 1) : ‖U * A‖ = ‖A‖ := by
  apply (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp
  rw [norm_sq_trace, norm_sq_trace, transpose_mul]
  simp only [Matrix.mul_assoc, ← Matrix.mul_assoc Uᵀ U, hU, Matrix.one_mul]

open scoped Matrix.Norms.Frobenius in
private theorem norm_right_orthonormal {m n r : ℕ}
    (A : Matrix (Fin m) (Fin r) ℝ) (V : Matrix (Fin n) (Fin r) ℝ)
    (hV : Vᵀ * V = 1) : ‖A * Vᵀ‖ = ‖A‖ := by
  rw [← frobenius_norm_transpose, transpose_mul, transpose_transpose,
    norm_left_orthonormal V Aᵀ hV, frobenius_norm_transpose]

open scoped Matrix.Norms.Frobenius in
private theorem compact_bound {m n r : ℕ} (G : Matrix (Fin m) (Fin n) ℝ)
    (U : Matrix (Fin m) (Fin r) ℝ) (V : Matrix (Fin n) (Fin r) ℝ)
    (s : Fin r → ℝ) (hU : Uᵀ * U = 1) (hV : Vᵀ * V = 1)
    (hG : G = U * diagonal s * Vᵀ) (i : Fin r) : ‖s i‖ ≤ ‖G‖ := by
  rw [hG, norm_right_orthonormal _ V hV, norm_left_orthonormal U _ hU]
  simpa using norm_apply_le_frobenius_norm (diagonal s) i i

private theorem scalar_tendsto_one (x : ℝ) (hx : x ∈ Ioc 0 1) :
    Tendsto (fun k : ℕ => polarNewtonSchulzScalar^[k] x) atTop (𝓝 1) := by
  let a := fun k : ℕ => polarNewtonSchulzScalar^[k] x
  have hmem (k : ℕ) : a k ∈ Ioc 0 1 := by
    induction k with
    | zero => exact hx
    | succ k ih =>
      dsimp only [a]
      rw [iterate_succ_apply']
      change polarNewtonSchulzScalar (a k) ∈ Ioc 0 1
      apply polarNewtonSchulzScalar_mem_Ioc ih.1
      have hsqrt : (Real.sqrt 3) ^ 2 = 3 := Real.sq_sqrt (by norm_num)
      nlinarith [Real.sqrt_nonneg 3, ih.2]
  have hmono : Monotone a := monotone_nat_of_le_succ fun k => by
    dsimp only [a]
    rw [iterate_succ_apply']
    change a k ≤ polarNewtonSchulzScalar (a k)
    obtain hlt | heq := lt_or_eq_of_le (hmem k).2
    · exact (lt_polarNewtonSchulzScalar (hmem k).1 hlt).le
    · simp [heq]
  have hbdd : BddAbove (range a) := ⟨1, by rintro _ ⟨k, rfl⟩; exact (hmem k).2⟩
  let L := ⨆ k, a k
  have hLpos : 0 < L := lt_of_lt_of_le hx.1 (le_ciSup hbdd 0)
  have hLle : L ≤ 1 := ciSup_le fun k => (hmem k).2
  have hlim : Tendsto a atTop (𝓝 L) := tendsto_atTop_ciSup hmono hbdd
  have hcont : Continuous polarNewtonSchulzScalar :=
    (continuous_const.mul continuous_id |>.sub (continuous_id.pow 3)).div_const 2
  have hlimsucc : Tendsto (fun k => polarNewtonSchulzScalar (a k)) atTop (𝓝 L) := by
    simpa only [Function.comp_def, a, iterate_succ_apply'] using hlim.comp (tendsto_add_atTop_nat 1)
  have hfix : polarNewtonSchulzScalar L = L :=
    tendsto_nhds_unique ((hcont.tendsto L).comp hlim) hlimsucc
  have hprod : L * (L ^ 2 - 1) = 0 := by
    rw [polarNewtonSchulzScalar] at hfix
    nlinarith [hfix]
  have hLsq : L ^ 2 = 1 :=
    sub_eq_zero.mp ((mul_eq_zero.mp hprod).resolve_left (ne_of_gt hLpos))
  have hL : L = 1 := by nlinarith
  simpa only [a, hL] using hlim

private theorem coordinate_orthonormal {p r : ℕ} (e : Fin r ↪ Fin p) :
    ((1 : Matrix (Fin p) (Fin p) ℝ).submatrix id e)ᵀ *
      (1 : Matrix (Fin p) (Fin p) ℝ).submatrix id e = 1 := by
  rw [transpose_submatrix, transpose_one]
  calc
    _ = (1 : Matrix (Fin p) (Fin p) ℝ).submatrix e e := by
      simpa using (one_submatrix_mul (e : Fin r → Fin p) (Equiv.refl (Fin p))
        ((1 : Matrix (Fin p) (Fin p) ℝ).submatrix id e))
    _ = 1 := submatrix_one_embedding e

private theorem coordinate_diagonal {m n : ℕ} (d : Fin n → ℝ) :
    (1 : Matrix (Fin m) (Fin m) ℝ).submatrix id (Fin.castLE (Nat.min_le_left m n)) *
      diagonal (fun k : Fin (min m n) => d (Fin.castLE (Nat.min_le_right m n) k)) *
      ((1 : Matrix (Fin n) (Fin n) ℝ).submatrix id
        (Fin.castLE (Nat.min_le_right m n)))ᵀ =
      of (fun (i : Fin m) (j : Fin n) => if i.val = j.val then d j else 0) := by
  ext i j
  rw [Matrix.mul_apply]
  simp only [Matrix.mul_diagonal, Matrix.submatrix_apply, Matrix.transpose_apply,
    Matrix.one_apply, Matrix.of_apply, Fin.ext_iff, Fin.val_castLE, id_eq]
  by_cases hj : j.val < m
  · let k : Fin (min m n) := ⟨j.val, Nat.lt_min.mpr ⟨hj, j.isLt⟩⟩
    rw [Finset.sum_eq_single k]
    · have hcast : Fin.castLE (Nat.min_le_right m n) k = j := Fin.ext rfl
      simp [k, hcast]
    · intro l _ hl
      have hlj : j.val ≠ l.val := fun h => hl (Fin.ext h.symm)
      simp [hlj]
    · simp
  · have hij : i.val ≠ j.val := fun h => hj (h ▸ i.isLt)
    have hlj (l : Fin (min m n)) : j.val ≠ l.val :=
      fun h => hj (h ▸ lt_of_lt_of_le l.isLt (Nat.min_le_left m n))
    simp [hij, hlj]

open scoped Matrix.Norms.Frobenius in
private theorem normalized_converges {m n : ℕ}
    (A : Matrix (Fin m) (Fin n) ℝ) (hA : A ≠ 0) :
    Tendsto (fun k : ℕ => polarNewtonSchulz^[k] (‖A‖⁻¹ • A)) atTop (𝓝 A.polarFactor) := by
  let h := MathlibExt.LinearAlgebra.Matrix.RealSVDWanted.real_singular_value_decomposition m n A
  let U := h.choose
  let V := h.choose_spec.choose
  let σ := h.choose_spec.choose_spec.choose
  have hspec : (∀ j, 0 ≤ σ j) ∧ (∀ j, m ≤ j.val → σ j = 0) ∧
      U ∈ orthogonalGroup (Fin m) ℝ ∧ V ∈ orthogonalGroup (Fin n) ℝ ∧
      A = U * of (fun (i : Fin m) (j : Fin n) => if i.val = j.val then σ j else 0) * Vᵀ :=
    h.choose_spec.choose_spec.choose_spec
  obtain ⟨hσ, hzero, hU, hV, hfactor⟩ := hspec
  have hUtU := (mem_orthogonalGroup_iff' (Fin m) ℝ).mp hU
  have hVtV := (mem_orthogonalGroup_iff' (Fin n) ℝ).mp hV
  let D : Matrix (Fin m) (Fin n) ℝ := of fun i j => if i.val = j.val then σ j else 0
  have hnormD : ‖D‖ = ‖A‖ := by
    rw [hfactor, norm_right_orthonormal _ V hVtV, norm_left_orthonormal U _ hUtU]
  have hbound (j : Fin n) : σ j ≤ ‖A‖ := by
    by_cases hj : m ≤ j.val
    · rw [hzero j hj]
      exact norm_nonneg A
    · have hi : j.val < m := Nat.lt_of_not_ge hj
      have hb := norm_apply_le_frobenius_norm D (⟨j.val, hi⟩ : Fin m) j
      simpa only [D, Matrix.of_apply, ite_true, Real.norm_eq_abs, abs_of_nonneg (hσ j),
        hnormD] using hb
  have hnorm : 0 < ‖A‖ := norm_pos_iff.mpr hA
  let d := fun j => ‖A‖⁻¹ * σ j
  have hd (j : Fin n) : d j ∈ Icc 0 1 := by
    dsimp only [d]
    refine ⟨mul_nonneg (inv_nonneg.mpr hnorm.le) (hσ j), ?_⟩
    rw [mul_comm, ← div_eq_mul_inv]
    exact (div_le_one hnorm).mpr (hbound j)
  have hscaled : ‖A‖⁻¹ • A =
      U * of (fun (i : Fin m) (j : Fin n) => if i.val = j.val then d j else 0) * Vᵀ := by
    have hD : of (fun (i : Fin m) (j : Fin n) => if i.val = j.val then d j else 0) =
        ‖A‖⁻¹ • D := by
      ext i j
      simp [d, D, mul_ite]
    rw [hD, Matrix.mul_smul, Matrix.smul_mul, hfactor]
  let eₘ : Fin (min m n) ↪ Fin m :=
    ⟨Fin.castLE (Nat.min_le_left m n), Fin.castLE_injective _⟩
  let eₙ : Fin (min m n) ↪ Fin n :=
    ⟨Fin.castLE (Nat.min_le_right m n), Fin.castLE_injective _⟩
  let Eₘ := (1 : Matrix (Fin m) (Fin m) ℝ).submatrix id eₘ
  let Eₙ := (1 : Matrix (Fin n) (Fin n) ℝ).submatrix id eₙ
  let U' := U * Eₘ
  let V' := V * Eₙ
  have hU' : U'ᵀ * U' = 1 := by
    simp only [U', transpose_mul, Matrix.mul_assoc, ← Matrix.mul_assoc Uᵀ U,
      hUtU, Matrix.one_mul]
    exact coordinate_orthonormal eₘ
  have hV' : V'ᵀ * V' = 1 := by
    simp only [V', transpose_mul, Matrix.mul_assoc, ← Matrix.mul_assoc Vᵀ V,
      hVtV, Matrix.one_mul]
    exact coordinate_orthonormal eₙ
  have hcompact (f : Fin n → ℝ) : U' * diagonal (fun k => f (eₙ k)) * V'ᵀ =
      U * of (fun (i : Fin m) (j : Fin n) => if i.val = j.val then f j else 0) * Vᵀ := by
    change (U * Eₘ) * diagonal (fun k => f (eₙ k)) * (V * Eₙ)ᵀ = _
    rw [transpose_mul]
    have hdiag : Eₘ * diagonal (fun k => f (eₙ k)) * Eₙᵀ =
        of (fun (i : Fin m) (j : Fin n) => if i.val = j.val then f j else 0) :=
      coordinate_diagonal f
    simp only [Matrix.mul_assoc, ← hdiag]
  have hscaled' : ‖A‖⁻¹ • A = U' * diagonal (fun k => d (eₙ k)) * V'ᵀ := by
    rw [hcompact, hscaled]
  have hiter (k : ℕ) : polarNewtonSchulz^[k] (‖A‖⁻¹ • A) =
      U * of (fun (i : Fin m) (j : Fin n) =>
        if i.val = j.val then polarNewtonSchulzScalar^[k] (d j) else 0) * Vᵀ := by
    rw [hscaled', polarNewtonSchulz_iterate_factorization U' V' _ hU' hV']
    exact hcompact (fun j => polarNewtonSchulzScalar^[k] (d j))
  have hlim : Tendsto (fun k : ℕ => of (fun (i : Fin m) (j : Fin n) =>
      if i.val = j.val then polarNewtonSchulzScalar^[k] (d j) else 0)) atTop
      (𝓝 (of (fun (i : Fin m) (j : Fin n) =>
        if i.val = j.val then (if 0 < σ j then (1 : ℝ) else 0) else 0))) := by
    apply tendsto_pi_nhds.mpr
    intro i
    apply tendsto_pi_nhds.mpr
    intro j
    by_cases hij : i.val = j.val
    · simp only [Matrix.of_apply, hij, ite_true]
      by_cases hj : 0 < σ j
      · simp only [hj, ite_true]
        exact scalar_tendsto_one (d j) ⟨mul_pos (inv_pos.mpr hnorm) hj, (hd j).2⟩
      · have hz : σ j = 0 := le_antisymm (le_of_not_gt hj) (hσ j)
        have hdz : d j = 0 := by simp [d, hz]
        have hk (k : ℕ) : polarNewtonSchulzScalar^[k] (d j) = 0 := by
          rw [hdz]
          exact Function.iterate_fixed polarNewtonSchulzScalar_zero k
        simpa only [hj, ite_false, hk] using
          (tendsto_const_nhds : Tendsto (fun _ : ℕ => (0 : ℝ)) atTop (𝓝 0))
    · simpa only [Matrix.of_apply, hij, ite_false] using
        (tendsto_const_nhds : Tendsto (fun _ : ℕ => (0 : ℝ)) atTop (𝓝 0))
  have hcont : Continuous (fun B : Matrix (Fin m) (Fin n) ℝ => U * B * Vᵀ) :=
    (continuous_const.matrix_mul continuous_id).matrix_mul continuous_const
  have htend := (hcont.tendsto _).comp hlim
  simpa only [Function.comp_def, ← hiter, polarFactor, U, V, σ, h] using htend


open scoped Matrix.Norms.Frobenius in
/-- Dividing a nonzero matrix by its Frobenius norm puts every positive singular value in
$(0,1]$ and preserves its canonical polar factor. The cubic Newton–Schulz iteration started
from this normalized matrix converges to the original canonical factor. This follows from
the singular-value reduction in *The Polar Express*, arXiv:2505.16932v5, §2, together with
the Frobenius bound on each singular value. -/
public theorem polarNewtonSchulz_normalized {m n r : ℕ} (G : Matrix (Fin m) (Fin n) ℝ) (hG₀ : G ≠ 0)
    (U : Matrix (Fin m) (Fin r) ℝ) (V : Matrix (Fin n) (Fin r) ℝ) (s : Fin r → ℝ)
    (hU : Uᵀ * U = 1) (hV : Vᵀ * V = 1) (hG : G = U * diagonal s * Vᵀ)
    (hs : ∀ i, 0 < s i) :
    let X : Matrix (Fin m) (Fin n) ℝ := ‖G‖⁻¹ • G
    (∀ i, s i / ‖G‖ ∈ Ioc 0 1) ∧ X.polarFactor = G.polarFactor ∧
      Tendsto (fun k : ℕ => (polarNewtonSchulz^[k]) X) atTop (𝓝 G.polarFactor)
    := by
  have hnorm : 0 < ‖G‖ := norm_pos_iff.mpr hG₀
  have hvalues : ∀ i, s i / ‖G‖ ∈ Ioc 0 1 := by
    intro i
    refine ⟨div_pos (hs i) hnorm, (div_le_one hnorm).mpr ?_⟩
    simpa only [Real.norm_eq_abs, abs_of_pos (hs i)] using
      compact_bound G U V s hU hV hG i
  let X : Matrix (Fin m) (Fin n) ℝ := ‖G‖⁻¹ • G
  have hnormX : ‖X‖ = 1 := by
    rw [norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hnorm),
      inv_mul_cancel₀ hnorm.ne']
  have hX : X ≠ 0 := by
    intro hz
    have : ‖X‖ = 0 := norm_eq_zero.mpr hz
    rw [hnormX] at this
    norm_num at this
  have hlimG := normalized_converges G hG₀
  have hlimX := normalized_converges X hX
  simp only [hnormX, inv_one, one_smul] at hlimX
  exact ⟨hvalues, tendsto_nhds_unique hlimX hlimG, hlimG⟩

end Matrix
