/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Analysis.InnerProductSpace.Spectrum
public import Mathlib.Analysis.Matrix.Hermitian
public import Mathlib.Analysis.Matrix.Normed
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import MathlibExt.Analysis.InnerProductSpace.KantorovichInequality


/-!
# Principal components and factor least squares

`WantedExt.Economics.principal_components_solve_factor_least_squares` proves uniqueness
of the optimal loadings for each normalized factor matrix, the top-eigenvalue trace
bound and its attainment, and the joint least-squares minimum. The proof completes the
square and bounds eigenbasis weights between zero and one with total mass equal to the rank.

## Main results

- `WantedExt.Economics.principal_components_solve_factor_least_squares`.

Source: J. Bai, "Inferential theory for factor models of large dimensions", Econometrica
71(1):135–171 (2003), Section 2, https://doi.org/10.1111/1468-0262.00392, for the reduction
to maximizing `tr(Fᵀ X Xᵀ F)` under `Fᵀ F / T = I_r` and the principal-components solution.
-/

@[expose] public section

namespace WantedExt.Economics

open Matrix
open scoped Matrix.Norms.Frobenius

private theorem norm_sq_trace (m n : ℕ) (A : Matrix (Fin m) (Fin n) ℝ) :
    ‖A‖ ^ 2 = trace (Aᵀ * A) := by
  rw [frobenius_norm_def, ← Real.sqrt_eq_rpow, Real.sq_sqrt]
  · simp only [Real.rpow_two, Real.norm_eq_abs, sq_abs]
    change (∑ i, ∑ j, A i j ^ 2) = ∑ j, ∑ i, A i j * A i j
    simp only [← pow_two]
    exact Finset.sum_comm
  · exact Finset.sum_nonneg fun i _ => Finset.sum_nonneg fun j _ =>
      Real.rpow_nonneg (norm_nonneg _) _

private theorem cross_symm (m n : ℕ) (A B : Matrix (Fin m) (Fin n) ℝ) :
    trace (Aᵀ * B) = trace (Bᵀ * A) := by
  rw [← trace_transpose, transpose_mul, transpose_transpose]

private theorem matrix_sub_sq (m n : ℕ) (A B : Matrix (Fin m) (Fin n) ℝ) :
    ‖A - B‖ ^ 2 = ‖A‖ ^ 2 - 2 * trace (Aᵀ * B) + ‖B‖ ^ 2 := by
  rw [norm_sq_trace, transpose_sub, Matrix.sub_mul, Matrix.mul_sub, Matrix.mul_sub,
    trace_sub, trace_sub, trace_sub, cross_symm m n B A,
    ← norm_sq_trace, ← norm_sq_trace]
  ring

private theorem norm_mul_sq (m r n : ℕ) (a : ℝ)
    (F : Matrix (Fin m) (Fin r) ℝ) (hF : Fᵀ * F = a • 1)
    (B : Matrix (Fin r) (Fin n) ℝ) :
    ‖F * B‖ ^ 2 = a * ‖B‖ ^ 2 := by
  rw [norm_sq_trace, transpose_mul, Matrix.mul_assoc Bᵀ, ← Matrix.mul_assoc Fᵀ,
    hF, Matrix.smul_mul, Matrix.one_mul, Matrix.mul_smul, trace_smul, ← norm_sq_trace]
  rfl

private theorem fixed_residual (m r n : ℕ) (a : ℝ) (ha : a ≠ 0)
    (X : Matrix (Fin m) (Fin n) ℝ) (F : Matrix (Fin m) (Fin r) ℝ)
    (hF : Fᵀ * F = a • 1) (B : Matrix (Fin r) (Fin n) ℝ) :
    let L := a⁻¹ • (Fᵀ * X)
    ‖X - F * B‖ ^ 2 = ‖X - F * L‖ ^ 2 + a * ‖L - B‖ ^ 2 := by
  dsimp only
  have hc (C : Matrix (Fin r) (Fin n) ℝ) :
      trace (Xᵀ * (F * C)) = a * trace ((a⁻¹ • (Fᵀ * X))ᵀ * C) := by
    simp only [transpose_smul, transpose_mul, transpose_transpose, Matrix.smul_mul,
      trace_smul, smul_eq_mul]
    rw [Matrix.mul_assoc, ← mul_assoc a, mul_inv_cancel₀ ha, one_mul]
  rw [matrix_sub_sq, matrix_sub_sq m n, matrix_sub_sq r n,
    norm_mul_sq m r n a F hF, norm_mul_sq m r n a F hF,
    hc, hc, ← norm_sq_trace]
  ring

private theorem fixed_value (m r n : ℕ) (a : ℝ) (ha : a ≠ 0)
    (X : Matrix (Fin m) (Fin n) ℝ) (F : Matrix (Fin m) (Fin r) ℝ)
    (hF : Fᵀ * F = a • 1) :
    ‖X - F * (a⁻¹ • (Fᵀ * X))‖ ^ 2 =
      trace (Xᵀ * X) - a⁻¹ * trace (Fᵀ * (X * Xᵀ) * F) := by
  have ht : trace ((Fᵀ * X)ᵀ * (Fᵀ * X)) =
      trace (Fᵀ * (X * Xᵀ) * F) := by
    rw [transpose_mul, transpose_transpose]
    rw [trace_mul_comm, Matrix.mul_assoc, ← Matrix.mul_assoc X,
      ← Matrix.mul_assoc]
  have hc : trace (Xᵀ * (F * (a⁻¹ • (Fᵀ * X)))) =
      a⁻¹ * trace (Fᵀ * (X * Xᵀ) * F) := by
    rw [Matrix.mul_smul, Matrix.mul_smul, trace_smul]
    change a⁻¹ * trace (Xᵀ * (F * (Fᵀ * X))) = _
    rw [← Matrix.mul_assoc, ← transpose_transpose F,
      ← transpose_mul, transpose_transpose, ht, transpose_transpose]
  have hn : ‖a⁻¹ • (Fᵀ * X)‖ ^ 2 =
      a⁻¹ ^ 2 * trace (Fᵀ * (X * Xᵀ) * F) := by
    rw [norm_smul, mul_pow, Real.norm_eq_abs, sq_abs, norm_sq_trace, ht]
  rw [matrix_sub_sq, norm_mul_sq m r n a F hF, hc, hn, norm_sq_trace]
  field_simp
  ring

private theorem fixed_result (m r n : ℕ) (a : ℝ) (ha : 0 < a)
    (X : Matrix (Fin m) (Fin n) ℝ) (F : Matrix (Fin m) (Fin r) ℝ)
    (hF : Fᵀ * F = a • 1) :
    let L := a⁻¹ • (Fᵀ * X)
    (∀ B, ‖X - F * L‖ ^ 2 ≤ ‖X - F * B‖ ^ 2) ∧
    (∀ B, ‖X - F * B‖ ^ 2 = ‖X - F * L‖ ^ 2 ↔ B = L) ∧
    ‖X - F * L‖ ^ 2 = trace (Xᵀ * X) - a⁻¹ * trace (Fᵀ * (X * Xᵀ) * F) := by
  dsimp only
  refine ⟨?_, ?_, fixed_value m r n a (ne_of_gt ha) X F hF⟩
  · intro B
    rw [fixed_residual m r n a (ne_of_gt ha) X F hF B]
    exact le_add_of_nonneg_right (mul_nonneg ha.le (sq_nonneg _))
  · intro B
    rw [fixed_residual m r n a (ne_of_gt ha) X F hF B]
    constructor
    · intro h
      have hz : ‖a⁻¹ • (Fᵀ * X) - B‖ ^ 2 = 0 := by
        have : a * ‖a⁻¹ • (Fᵀ * X) - B‖ ^ 2 = 0 := by linarith
        exact (mul_eq_zero.mp this).resolve_left (ne_of_gt ha)
      have := (norm_eq_zero.mp ((sq_eq_zero_iff).mp hz))
      exact (sub_eq_zero.mp this).symm
    · rintro rfl
      simp

private noncomputable def column (m r : ℕ) (F : Matrix (Fin m) (Fin r) ℝ)
    (j : Fin r) : EuclideanSpace ℝ (Fin m) := WithLp.toLp 2 (fun t => F t j)

private theorem column_inner (m r : ℕ) (F : Matrix (Fin m) (Fin r) ℝ)
    (i j : Fin r) : inner ℝ (column m r F i) (column m r F j) = (Fᵀ * F) i j := by
  simp [column, PiLp.inner_apply, RCLike.inner_apply, Matrix.mul_apply, mul_comm]

private theorem column_orthonormal (m r : ℕ) (F : Matrix (Fin m) (Fin r) ℝ)
    (hF : Fᵀ * F = 1) : Orthonormal ℝ (column m r F) := by
  rw [orthonormal_iff_ite]
  intro i j
  rw [column_inner, hF]
  simp [Matrix.one_apply]

private theorem quadratic_trace (m r : ℕ) (M : Matrix (Fin m) (Fin m) ℝ)
    (F : Matrix (Fin m) (Fin r) ℝ) :
    trace (Fᵀ * M * F) = ∑ j, inner ℝ (column m r F j)
      (M.toEuclideanLin (column m r F j)) := by
  rw [Matrix.mul_assoc]
  simp [trace, Matrix.mul_apply, column, PiLp.inner_apply, RCLike.inner_apply,
    Matrix.toLpLin_apply, Matrix.mulVec, dotProduct, mul_comm]

private theorem sum_first (T r : ℕ) (hrT : r ≤ T) (f : Fin T → ℝ) :
    (∑ i : Fin T, if i.val < r then f i else 0) =
      ∑ j : Fin r, f (Fin.castLE hrT j) := by
  rw [← Finset.sum_filter]
  symm
  apply Finset.sum_bij (fun j _ => Fin.castLE hrT j)
  · intro j _
    simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    exact j.isLt
  · intro i _ j _ hij
    exact Fin.castLE_injective hrT hij
  · intro i hi
    have hir : i.val < r := (Finset.mem_filter.mp hi).2
    exact ⟨⟨i.val, hir⟩, Finset.mem_univ _, Fin.ext rfl⟩
  · intro j _
    rfl

private theorem weighted_top (T r : ℕ) (hr : 1 ≤ r) (hrT : r ≤ T)
    (lam w : Fin T → ℝ) (hlam : Antitone lam)
    (hw0 : ∀ i, 0 ≤ w i) (hw1 : ∀ i, w i ≤ 1) (hws : ∑ i, w i = (r : ℝ)) :
    ∑ i, w i * lam i ≤ ∑ j : Fin r, lam (Fin.castLE hrT j) := by
  have hr0 : 0 < r := hr
  let k : Fin T := ⟨r - 1, lt_of_lt_of_le (Nat.sub_lt hr0 (by decide)) hrT⟩
  have hk (i : Fin T) : (lam i - lam k) * w i ≤
      if i.val < r then lam i - lam k else 0 := by
    by_cases hi : i.val < r
    · rw [ite_eq_left hi]
      have hik : i ≤ k := by
        change i.val ≤ r - 1
        omega
      have := hlam hik
      nlinarith [hw1 i]
    · rw [ite_eq_right hi]
      have hki : k ≤ i := by
        change r - 1 ≤ i.val
        omega
      exact mul_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr (hlam hki)) (hw0 i)
  have hs := Finset.sum_le_sum (fun i (_ : i ∈ Finset.univ) => hk i)
  rw [sum_first T r hrT] at hs
  simp only [sub_mul, Finset.sum_sub_distrib, ← Finset.mul_sum, hws,
    Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul] at hs
  have he : (∑ i, lam i * w i) = ∑ i, w i * lam i := by
    apply Finset.sum_congr rfl
    intro i _
    ring
  rw [he] at hs
  linarith

private theorem trace_bound_unit (T r : ℕ) (hr : 1 ≤ r) (hrT : r ≤ T)
    (M : Matrix (Fin T) (Fin T) ℝ) (hM : M.toEuclideanLin.IsSymmetric)
    (F : Matrix (Fin T) (Fin r) ℝ) (hF : Fᵀ * F = 1) :
    trace (Fᵀ * M * F) ≤
      ∑ j : Fin r, hM.eigenvalues (by simp) (Fin.castLE hrT j) := by
  let hn : Module.finrank ℝ (EuclideanSpace ℝ (Fin T)) = T := by simp
  let b := hM.eigenvectorBasis hn
  let w : Fin T → ℝ := fun i => ∑ j, (b.repr (column T r F j) i) ^ 2
  have ho := column_orthonormal T r F hF
  have hw0 (i) : 0 ≤ w i := Finset.sum_nonneg fun j _ => sq_nonneg _
  have hw1 (i) : w i ≤ 1 := by
    have h := ho.sum_inner_products_le (b i) (s := Finset.univ)
    simpa only [w, b.repr_apply_apply, real_inner_comm,
      Real.norm_eq_abs, sq_abs, b.norm_eq_one, one_pow] using h
  have hws : ∑ i, w i = (r : ℝ) := by
    change (∑ i, ∑ j, (b.repr (column T r F j) i) ^ 2) = _
    rw [Finset.sum_comm]
    simp only [b,
      MathlibExt.Analysis.InnerProductSpace.KantorovichInequality.sum_weights_eq_norm_sq,
      ho.norm_eq_one, one_pow, Finset.sum_const, Finset.card_univ,
      Fintype.card_fin, nsmul_eq_mul, mul_one]
  have ht : trace (Fᵀ * M * F) = ∑ i, w i * hM.eigenvalues hn i := by
    rw [quadratic_trace]
    simp_rw [
      MathlibExt.Analysis.InnerProductSpace.KantorovichInequality.rayleigh_eq_weighted_sum hM hn]
    rw [Finset.sum_comm]
    simp only [w, Finset.sum_mul, b]
  rw [ht]
  exact weighted_top T r hr hrT _ w (hM.eigenvalues_antitone hn) hw0 hw1 hws

private theorem gram_scaled (T r : ℕ) (a : ℝ) (F : Matrix (Fin T) (Fin r) ℝ) :
    (a • F)ᵀ * (a • F) = (a * a) • (Fᵀ * F) := by
  rw [transpose_smul, Matrix.smul_mul, Matrix.mul_smul, smul_smul]

private theorem trace_scaled (T r : ℕ) (a : ℝ) (M : Matrix (Fin T) (Fin T) ℝ)
    (F : Matrix (Fin T) (Fin r) ℝ) :
    trace ((a • F)ᵀ * M * (a • F)) = a ^ 2 * trace (Fᵀ * M * F) := by
  rw [transpose_smul, Matrix.smul_mul, Matrix.smul_mul, Matrix.mul_smul,
    trace_smul, trace_smul]
  change a * (a * trace (Fᵀ * M * F)) = _
  ring

private theorem trace_bound (T r : ℕ) (hr : 1 ≤ r) (hrT : r ≤ T)
    (M : Matrix (Fin T) (Fin T) ℝ) (hM : M.toEuclideanLin.IsSymmetric)
    (F : Matrix (Fin T) (Fin r) ℝ) (hF : Fᵀ * F = (T : ℝ) • 1) :
    trace (Fᵀ * M * F) ≤
      (T : ℝ) * ∑ j : Fin r, hM.eigenvalues (by simp) (Fin.castLE hrT j) := by
  have hT : (0 : ℝ) < T := Nat.cast_pos.mpr (lt_of_lt_of_le (by omega : 0 < r) hrT)
  let a : ℝ := (Real.sqrt (T : ℝ))⁻¹
  have ha : a ^ 2 * (T : ℝ) = 1 := by
    dsimp [a]
    rw [inv_pow, Real.sq_sqrt hT.le, inv_mul_cancel₀ (ne_of_gt hT)]
  have hU : (a • F)ᵀ * (a • F) = 1 := by
    rw [gram_scaled, hF, smul_smul, ← pow_two, ha, one_smul]
  have hb := trace_bound_unit T r hr hrT M hM (a • F) hU
  rw [trace_scaled] at hb
  have h := mul_le_mul_of_nonneg_left hb hT.le
  rw [← mul_assoc, mul_comm (T : ℝ) (a ^ 2), ha, one_mul] at h
  exact h

private theorem principal_attains (T r : ℕ) (hrT : r ≤ T)
    (M : Matrix (Fin T) (Fin T) ℝ) (lam : Fin T → ℝ)
    (v : Fin T → EuclideanSpace ℝ (Fin T)) (hv : Orthonormal ℝ v)
    (heig : ∀ j, M.toEuclideanLin (v j) = lam j • v j) :
    let Fpc : Matrix (Fin T) (Fin r) ℝ :=
      fun t j => Real.sqrt (T : ℝ) * v (Fin.castLE hrT j) t
    Fpcᵀ * Fpc = (T : ℝ) • 1 ∧
      trace (Fpcᵀ * M * Fpc) = (T : ℝ) * ∑ j : Fin r, lam (Fin.castLE hrT j) := by
  let V : Matrix (Fin T) (Fin r) ℝ := fun t j => v (Fin.castLE hrT j) t
  have hcol (j) : column T r V j = v (Fin.castLE hrT j) := by
    ext t
    rfl
  have hV : Vᵀ * V = 1 := by
    ext i j
    rw [← column_inner, hcol, hcol]
    simpa only [Matrix.one_apply, (Fin.castLE_injective hrT).eq_iff] using
      (orthonormal_iff_ite.mp hv) (Fin.castLE hrT i) (Fin.castLE hrT j)
  have ht : trace (Vᵀ * M * V) = ∑ j : Fin r, lam (Fin.castLE hrT j) := by
    rw [quadratic_trace]
    simp_rw [hcol, heig, inner_smul_right, real_inner_self_eq_norm_sq,
      hv.norm_eq_one, one_pow, mul_one]
  change (Real.sqrt (T : ℝ) • V)ᵀ * (Real.sqrt (T : ℝ) • V) = (T : ℝ) • 1 ∧
    trace ((Real.sqrt (T : ℝ) • V)ᵀ * M * (Real.sqrt (T : ℝ) • V)) = _
  constructor
  · rw [gram_scaled, ← pow_two, Real.sq_sqrt (Nat.cast_nonneg T), hV]
  · rw [trace_scaled, Real.sq_sqrt (Nat.cast_nonneg T), ht]

/-- **Principal components solve the factor least squares problem.** Let `X` be a real
`T × N` matrix and `1 ≤ r ≤ T`. Let `λ₁ ≥ ⋯ ≥ λ_T` be the eigenvalues of `X * Xᵀ`, as Mathlib's
`LinearMap.IsSymmetric.eigenvalues` orders them, and let `v₁, …, v_T` be an orthonormal family
in `ℝ^T` with `(X * Xᵀ) v_j = λ_j v_j` for every `j`. Let `F̃` be the `T × r` matrix with
columns `√T • v₁, …, √T • v_r`. Then:
1. for every `T × r` matrix `F` with `Fᵀ * F = T • 1`, the loadings `B̃ = T⁻¹ • (Fᵀ * X)` are
   the unique minimizer of the squared Frobenius norm `‖X - F * B‖²` over `r × N` matrices
   `B`, and `‖X - F * B̃‖² = tr(Xᵀ * X) - T⁻¹ * tr(Fᵀ * (X * Xᵀ) * F)`;
2. every such `F` has `tr(Fᵀ * (X * Xᵀ) * F) ≤ T * (λ₁ + ⋯ + λ_r)`, and `F̃ᵀ * F̃ = T • 1` with
   `tr(F̃ᵀ * (X * Xᵀ) * F̃) = T * (λ₁ + ⋯ + λ_r)`;
3. with `B̃ = T⁻¹ • (F̃ᵀ * X)`, `‖X - F̃ * B̃‖² ≤ ‖X - F * B‖²` for every such `F` and every `B`,
   and `‖X - F̃ * B̃‖² = tr(Xᵀ * X) - (λ₁ + ⋯ + λ_r)`.

Source: J. Bai, "Inferential theory for factor models of large dimensions", Econometrica
71(1):135–171 (2003), Section 2, https://doi.org/10.1111/1468-0262.00392, for the reduction
to maximizing `tr(Fᵀ X Xᵀ F)` under `Fᵀ F / T = I_r` and the principal-components solution. -/
public theorem principal_components_solve_factor_least_squares
    (T N r : ℕ) (X : Matrix (Fin T) (Fin N) ℝ)
    (hr : 1 ≤ r) (hrT : r ≤ T)
    (v : Fin T → EuclideanSpace ℝ (Fin T)) (hv : Orthonormal ℝ v) :
    let S := (X * Xᵀ).toEuclideanLin
    let hS : S.IsSymmetric := Matrix.isSymmetric_toEuclideanLin_iff.mpr
      (by simpa using Matrix.isHermitian_mul_conjTranspose_self X)
    let hn : Module.finrank ℝ (EuclideanSpace ℝ (Fin T)) = T := by simp
    let lam := hS.eigenvalues hn
    ∀ (heig : ∀ j : Fin T, S (v j) = lam j • v j),
    let Fpc : Matrix (Fin T) (Fin r) ℝ :=
      fun t j => Real.sqrt (T : ℝ) * v (Fin.castLE hrT j) t
    let loading : Matrix (Fin T) (Fin r) ℝ → Matrix (Fin r) (Fin N) ℝ :=
      fun F => (T : ℝ)⁻¹ • (Fᵀ * X)
    let residual : Matrix (Fin T) (Fin r) ℝ → Matrix (Fin r) (Fin N) ℝ → ℝ :=
      fun F B => ‖X - F * B‖ ^ 2
    let topSum : ℝ := ∑ j : Fin r, lam (Fin.castLE hrT j)
    (∀ F : Matrix (Fin T) (Fin r) ℝ, Fᵀ * F = (T : ℝ) • 1 →
      (∀ B : Matrix (Fin r) (Fin N) ℝ, residual F (loading F) ≤ residual F B) ∧
      (∀ B : Matrix (Fin r) (Fin N) ℝ,
        residual F B = residual F (loading F) ↔ B = loading F) ∧
      residual F (loading F) =
        Matrix.trace (Xᵀ * X) - (T : ℝ)⁻¹ * Matrix.trace (Fᵀ * (X * Xᵀ) * F)) ∧
    ((∀ F : Matrix (Fin T) (Fin r) ℝ, Fᵀ * F = (T : ℝ) • 1 →
        Matrix.trace (Fᵀ * (X * Xᵀ) * F) ≤ (T : ℝ) * topSum) ∧
      Fpcᵀ * Fpc = (T : ℝ) • 1 ∧
      Matrix.trace (Fpcᵀ * (X * Xᵀ) * Fpc) = (T : ℝ) * topSum) ∧
    ((∀ F : Matrix (Fin T) (Fin r) ℝ, Fᵀ * F = (T : ℝ) • 1 →
        ∀ B : Matrix (Fin r) (Fin N) ℝ,
          residual Fpc (loading Fpc) ≤ residual F B) ∧
      residual Fpc (loading Fpc) = Matrix.trace (Xᵀ * X) - topSum) := by
  intro S hS hn lam heig Fpc loading residual topSum
  have hT : (0 : ℝ) < T := Nat.cast_pos.mpr (lt_of_lt_of_le hr hrT)
  have hfixed : ∀ F : Matrix (Fin T) (Fin r) ℝ, Fᵀ * F = (T : ℝ) • 1 →
      (∀ B, residual F (loading F) ≤ residual F B) ∧
      (∀ B, residual F B = residual F (loading F) ↔ B = loading F) ∧
      residual F (loading F) = trace (Xᵀ * X) -
        (T : ℝ)⁻¹ * trace (Fᵀ * (X * Xᵀ) * F) :=
    fun F hF => fixed_result T r N (T : ℝ) hT X F hF
  have hb : ∀ F : Matrix (Fin T) (Fin r) ℝ, Fᵀ * F = (T : ℝ) • 1 →
      trace (Fᵀ * (X * Xᵀ) * F) ≤ (T : ℝ) * topSum :=
    fun F hF => trace_bound T r hr hrT (X * Xᵀ) hS F hF
  have hp : Fpcᵀ * Fpc = (T : ℝ) • 1 ∧
      trace (Fpcᵀ * (X * Xᵀ) * Fpc) = (T : ℝ) * topSum :=
    principal_attains T r hrT (X * Xᵀ) lam v hv heig
  have hval : residual Fpc (loading Fpc) = trace (Xᵀ * X) - topSum := by
    have h := (hfixed Fpc hp.1).2.2
    rw [hp.2, ← mul_assoc, inv_mul_cancel₀ (ne_of_gt hT), one_mul] at h
    exact h
  refine ⟨hfixed, ⟨hb, hp⟩, ⟨?_, hval⟩⟩
  intro F hF B
  have hmin : residual Fpc (loading Fpc) ≤ residual F (loading F) := by
    rw [hval, (hfixed F hF).2.2]
    have h := mul_le_mul_of_nonneg_left (hb F hF) (inv_nonneg.mpr hT.le)
    rw [← mul_assoc, inv_mul_cancel₀ (ne_of_gt hT), one_mul] at h
    linarith
  exact hmin.trans ((hfixed F hF).1 B)

end WantedExt.Economics
