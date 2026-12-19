/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Geometry.Manifold.Lorentzian.Connection
public import MathlibExt.Analysis.ODE.LinearSystemFundamentalMatrix

import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.SpecialFunctions.ExpDeriv

/-!
# Matrix Raychaudhuri focusing theorem and curvature symmetries

This module proves:

1. **2D Matrix Raychaudhuri focusing theorem (`exists_det_eq_zero_of_jacobi_matrix`)**:
   If `A, A', R : ℝ → Matrix (Fin 2) (Fin 2) ℝ` satisfy the matrix Jacobi ODE `A'' = -R A` on
   `[0, b]` with `A 0 = 1`, `A' 0` symmetric, `R t` symmetric with `tr (R t) ≥ 0`, and
   `θ₀ := tr (A' 0) < 0`, then whenever `2 / (-θ₀) < b`, there exists `t₁ ∈ (0, b)` with
   `det (A t₁) = 0`. Moreover, for any nonzero `v : Fin 2 → ℝ` with `A t₁ *ᵥ v = 0`, we have
   `A' t₁ *ᵥ v ≠ 0` (`mulVec_deriv_ne_zero_of_jacobi_matrix`).
2. **Pair symmetry of Riemann curvature (`g_extendCurvature_pair_symm`)**:
   From first Bianchi and metric antisymmetry in `Connection.lean`,
   `g(R(u, v) w, z) = g(R(w, z) u, v)`, and in particular the tidal operator
   `(u, w) ↦ g(R(u, k) k, w)` is symmetric.
3. **Metric derivative along a curve within a set (`hasDerivWithinAt_metricInCoord`)**:
   Coordinate-chart Levi-Civita product rule `d/dt G_q(α t)(u t, w t)` for `HasDerivWithinAt`.
-/

@[expose] public section

open Bundle Set Filter Topology
open scoped Manifold ContDiff Matrix

noncomputable section

namespace Lorentzian

namespace Spacetime

/-! ### 2×2 Matrix Raychaudhuri focusing theorem -/

private lemma hasDerivWithinAt_matrix_mul {s : Set ℝ} {t : ℝ}
    {A A' B B' : ℝ → Matrix (Fin 2) (Fin 2) ℝ}
    (hA : ∀ i j, HasDerivWithinAt (fun r ↦ A r i j) (A' t i j) s t)
    (hB : ∀ i j, HasDerivWithinAt (fun r ↦ B r i j) (B' t i j) s t)
    (i j : Fin 2) :
    HasDerivWithinAt (fun r ↦ (A r * B r) i j) ((A' t * B t + A t * B' t) i j) s t := by
  have hmul : (fun r ↦ (A r * B r) i j) =
      fun r ↦ A r i 0 * B r 0 j + A r i 1 * B r 1 j := by
    funext r; simp [Matrix.mul_apply, Fin.sum_univ_two]
  rw [hmul]
  have h0 := (hA i 0).mul (hB 0 j)
  have h1 := (hA i 1).mul (hB 1 j)
  refine (h0.add h1).congr_deriv ?_
  simp only [Matrix.add_apply, Matrix.mul_apply, Fin.sum_univ_two]
  ring

private lemma hasDerivWithinAt_matrix_det2 {s : Set ℝ} {t : ℝ}
    {A A' : ℝ → Matrix (Fin 2) (Fin 2) ℝ}
    (hA : ∀ i j, HasDerivWithinAt (fun r ↦ A r i j) (A' t i j) s t) :
    HasDerivWithinAt (fun r ↦ (A r).det)
      ((A' t 0 0 * A t 1 1 + A t 0 0 * A' t 1 1) -
        (A' t 0 1 * A t 1 0 + A t 0 1 * A' t 1 0)) s t := by
  have hdet : (fun r ↦ (A r).det) = fun r ↦ A r 0 0 * A r 1 1 - A r 0 1 * A r 1 0 := by
    funext r; exact Matrix.det_fin_two (A r)
  rw [hdet]
  exact ((hA 0 0).mul (hA 1 1)).sub ((hA 0 1).mul (hA 1 0))

/-- Explicit inverse of a 2×2 matrix via its adjugate: `inv2 M = (M.det)⁻¹ • M.adjugate`. -/
private def inv2 (M : Matrix (Fin 2) (Fin 2) ℝ) : Matrix (Fin 2) (Fin 2) ℝ :=
  (M.det)⁻¹ • M.adjugate

private lemma inv2_mul_self {M : Matrix (Fin 2) (Fin 2) ℝ} (hdet : M.det ≠ 0) :
    inv2 M * M = 1 := by
  dsimp only [inv2]
  rw [Matrix.smul_mul, Matrix.adjugate_mul, smul_smul, inv_mul_cancel₀ hdet, one_smul]

private lemma self_mul_inv2 {M : Matrix (Fin 2) (Fin 2) ℝ} (hdet : M.det ≠ 0) :
    M * inv2 M = 1 := by
  dsimp only [inv2]
  rw [Matrix.mul_smul, Matrix.mul_adjugate, smul_smul, inv_mul_cancel₀ hdet, one_smul]

private lemma differentiableWithinAt_inv2 {s : Set ℝ} {t : ℝ}
    {A A' : ℝ → Matrix (Fin 2) (Fin 2) ℝ}
    (hA : ∀ i j, HasDerivWithinAt (fun r ↦ A r i j) (A' t i j) s t)
    (hdet : (A t).det ≠ 0) (i j : Fin 2) :
    DifferentiableWithinAt ℝ (fun r ↦ inv2 (A r) i j) s t := by
  have hd_det : DifferentiableWithinAt ℝ (fun r ↦ (A r).det) s t :=
    (hasDerivWithinAt_matrix_det2 hA).differentiableWithinAt
  have hd_inv : DifferentiableWithinAt ℝ (fun r ↦ ((A r).det)⁻¹) s t :=
    hd_det.inv hdet
  have hd_adj : DifferentiableWithinAt ℝ (fun r ↦ (A r).adjugate i j) s t := by
    fin_cases i <;> fin_cases j
    · simpa [Matrix.adjugate_fin_two] using (hA 1 1).differentiableWithinAt
    · simpa [Matrix.adjugate_fin_two] using (hA 0 1).differentiableWithinAt.neg
    · simpa [Matrix.adjugate_fin_two] using (hA 1 0).differentiableWithinAt.neg
    · simpa [Matrix.adjugate_fin_two] using (hA 0 0).differentiableWithinAt
  have hEq : (fun r ↦ inv2 (A r) i j) = fun r ↦ ((A r).det)⁻¹ * (A r).adjugate i j := by
    funext r; simp [inv2]
  rw [hEq]
  exact hd_inv.mul hd_adj

/-- **2D Matrix Raychaudhuri focusing theorem (one-sided `HasDerivWithinAt` form).**
If `A, A', R : ℝ → Matrix (Fin 2) (Fin 2) ℝ` satisfy `A' = dA/dt` and `A'' = -R A` within `[0, b]`
with `A 0 = 1`, `(A' 0)ᵀ = A' 0`, `(R t)ᵀ = R t`, `tr (R t) ≥ 0`, `θ₀ := tr (A' 0) < 0`, and
`2 / (-θ₀) < b`, then there exists `t₁ ∈ (0, b)` with `(A t₁).det = 0`.

This is the one-sided `HasDerivWithinAt` counterpart on `[0, b]` of
`ScreenJacobi.exists_det_eq_zero` in `MathlibExt.Analysis.ODE.ScreenJacobiFocal` (which assumes
two-sided `HasDerivAt` at the left endpoint). -/
theorem exists_det_eq_zero_of_jacobi_matrix {b : ℝ}
    {A A' R : ℝ → Matrix (Fin 2) (Fin 2) ℝ}
    (hA : ∀ t ∈ Icc (0 : ℝ) b, ∀ i j, HasDerivWithinAt (fun r ↦ A r i j) (A' t i j) (Icc 0 b) t)
    (hA' : ∀ t ∈ Icc (0 : ℝ) b, ∀ i j,
      HasDerivWithinAt (fun r ↦ A' r i j) (-(R t * A t) i j) (Icc 0 b) t)
    (hA0 : A 0 = 1)
    (hB0_symm : (A' 0)ᵀ = A' 0)
    (hR_symm : ∀ t ∈ Icc (0 : ℝ) b, (R t)ᵀ = R t)
    (hR_tr : ∀ t ∈ Icc (0 : ℝ) b, 0 ≤ (R t).trace)
    (hθ0 : (A' 0).trace < 0)
    (hb : 2 / (-(A' 0).trace) < b) :
    ∃ t₁ ∈ Ioo (0 : ℝ) b, (A t₁).det = 0 := by
  have hb_pos : 0 < b := lt_trans (div_pos two_pos (neg_pos.mpr hθ0)) hb
  by_contra hno
  push Not at hno
  -- Choose `b' ∈ (2 / (-θ₀), b)` so `(A t).det ≠ 0` holds on the entire closed interval `[0, b']`.
  set θ₀ : ℝ := (A' 0).trace
  set b' : ℝ := (2 / (-θ₀) + b) / 2
  have hb'_gt : 2 / (-θ₀) < b' := by dsimp [b']; linarith
  have hb'_lt : b' < b := by dsimp [b']; linarith
  have hb'_pos : 0 < b' := lt_trans (div_pos two_pos (neg_pos.mpr hθ0)) hb'_gt
  have hsub : Icc (0 : ℝ) b' ⊆ Icc (0 : ℝ) b := Icc_subset_Icc le_rfl hb'_lt.le
  have hdet_ne : ∀ t ∈ Icc (0 : ℝ) b', (A t).det ≠ 0 := by
    intro t ht
    rcases eq_or_lt_of_le ht.1 with rfl | ht_pos
    · rw [hA0, Matrix.det_one]; exact one_ne_zero
    · exact hno t ⟨ht_pos, ht.2.trans_lt hb'_lt⟩
  -- Step 1: Wronskian `W t := (A' t)ᵀ * A t - (A t)ᵀ * A' t` vanishes identically on `[0, b']`.
  let W : ℝ → Matrix (Fin 2) (Fin 2) ℝ := fun t ↦ (A' t)ᵀ * A t - (A t)ᵀ * A' t
  have hW_zero : ∀ t ∈ Icc (0 : ℝ) b', W t = 0 := by
    intro t ht
    ext i j
    have hderiv : ∀ r ∈ Icc (0 : ℝ) b', HasDerivWithinAt (fun s ↦ W s i j) 0 (Icc 0 b') r := by
      intro r hr
      have hAr : ∀ a c, HasDerivWithinAt (fun s ↦ A s a c) (A' r a c) (Icc 0 b') r :=
        fun a c ↦ (hA r (hsub hr) a c).mono hsub
      have hA'r : ∀ a c, HasDerivWithinAt (fun s ↦ A' s a c) (-(R r * A r) a c) (Icc 0 b') r :=
        fun a c ↦ (hA' r (hsub hr) a c).mono hsub
      have h1 := hasDerivWithinAt_matrix_mul (A := fun s ↦ (A' s)ᵀ) (A' := fun s ↦ (-(R s * A s))ᵀ)
        (B := A) (B' := A') (fun a c ↦ by simpa [Matrix.transpose_apply] using hA'r c a) hAr i j
      have h2 := hasDerivWithinAt_matrix_mul (A := fun s ↦ (A s)ᵀ) (A' := fun s ↦ (A' s)ᵀ)
        (B := A') (B' := fun s ↦ -(R s * A s))
        (fun a c ↦ by simpa [Matrix.transpose_apply] using hAr c a)
        (fun a c ↦ by simpa [Matrix.neg_apply] using hA'r a c) i j
      refine (h1.sub h2).congr_deriv ?_
      have hR := hR_symm r (hsub hr)
      have hmat : (-(R r * A r))ᵀ * A r + (A' r)ᵀ * A' r -
          ((A' r)ᵀ * A' r + (A r)ᵀ * -(R r * A r)) = 0 := by
        rw [Matrix.transpose_neg, Matrix.transpose_mul, hR, Matrix.neg_mul, Matrix.mul_neg,
          Matrix.mul_assoc]
        abel
      exact congrArg (fun M : Matrix (Fin 2) (Fin 2) ℝ ↦ M i j) hmat
    have hconst : W t i j = W 0 i j :=
      (convex_Icc (0 : ℝ) b').is_const_of_fderivWithin_eq_zero
        (fun r hr ↦ (hderiv r hr).differentiableWithinAt)
        (fun r hr ↦ by
          ext
          have hfd := (hderiv r hr).hasFDerivWithinAt.fderivWithin
            (uniqueDiffOn_Icc hb'_pos r hr)
          simp [hfd])
        ht ⟨le_rfl, hb'_pos.le⟩
    rw [hconst]
    have hW0 : W 0 = 0 := by
      dsimp only [W]
      rw [hA0, Matrix.transpose_one, Matrix.mul_one, Matrix.one_mul, hB0_symm, sub_self]
    rw [hW0]
  -- Step 2: Define the expansion/shear matrix `B t := A' t * inv2 (A t)` on `[0, b']`.
  let B : ℝ → Matrix (Fin 2) (Fin 2) ℝ := fun t ↦ A' t * inv2 (A t)
  have hB_mul (t : ℝ) (ht : t ∈ Icc (0 : ℝ) b') : B t * A t = A' t := by
    dsimp only [B]; rw [Matrix.mul_assoc, inv2_mul_self (hdet_ne t ht), Matrix.mul_one]
  have hB0 : B 0 = A' 0 := by
    dsimp only [B, inv2]
    rw [hA0, Matrix.det_one, inv_one, one_smul, Matrix.adjugate_one, Matrix.mul_one]
  have hB_symm (t : ℝ) (ht : t ∈ Icc (0 : ℝ) b') : (B t)ᵀ = B t := by
    have hW := sub_eq_zero.mp (hW_zero t ht)
    have hinv_t : (inv2 (A t))ᵀ * (A t)ᵀ = 1 := by
      rw [← Matrix.transpose_mul, self_mul_inv2 (hdet_ne t ht), Matrix.transpose_one]
    calc (B t)ᵀ = (inv2 (A t))ᵀ * (A' t)ᵀ := by dsimp only [B]; rw [Matrix.transpose_mul]
      _ = (inv2 (A t))ᵀ * (A' t)ᵀ * (A t * inv2 (A t)) := by
          rw [self_mul_inv2 (hdet_ne t ht), Matrix.mul_one]
      _ = (inv2 (A t))ᵀ * ((A' t)ᵀ * A t) * inv2 (A t) := by simp only [Matrix.mul_assoc]
      _ = (inv2 (A t))ᵀ * ((A t)ᵀ * A' t) * inv2 (A t) := by rw [hW]
      _ = ((inv2 (A t))ᵀ * (A t)ᵀ) * (A' t * inv2 (A t)) := by simp only [Matrix.mul_assoc]
      _ = B t := by rw [hinv_t, Matrix.one_mul]
  -- Step 3: Riccati ODE `B' t = -R t - B t * B t` on `[0, b']`.
  have hB_deriv : ∀ t ∈ Icc (0 : ℝ) b', ∀ i j,
      HasDerivWithinAt (fun r ↦ B r i j) ((-R t - B t * B t) i j) (Icc 0 b') t := by
    intro t ht
    have hAt : ∀ a c, HasDerivWithinAt (fun r ↦ A r a c) (A' t a c) (Icc 0 b') t :=
      fun a c ↦ (hA t (hsub ht) a c).mono hsub
    have hA't : ∀ a c, HasDerivWithinAt (fun r ↦ A' r a c) (-(R t * A t) a c) (Icc 0 b') t :=
      fun a c ↦ (hA' t (hsub ht) a c).mono hsub
    have hB_diff (i j : Fin 2) : DifferentiableWithinAt ℝ (fun r ↦ B r i j) (Icc 0 b') t := by
      have hEq : (fun r ↦ B r i j) =
          fun r ↦ A' r i 0 * inv2 (A r) 0 j + A' r i 1 * inv2 (A r) 1 j := by
        funext r; simp [B, Matrix.mul_apply, Fin.sum_univ_two]
      rw [hEq]
      exact ((hA't i 0).differentiableWithinAt.mul
          (differentiableWithinAt_inv2 hAt (hdet_ne t ht) 0 j)).add
        ((hA't i 1).differentiableWithinAt.mul
          (differentiableWithinAt_inv2 hAt (hdet_ne t ht) 1 j))
    let dB : Matrix (Fin 2) (Fin 2) ℝ :=
      Matrix.of fun i j ↦ derivWithin (fun r ↦ B r i j) (Icc 0 b') t
    have hdB_has (i j : Fin 2) : HasDerivWithinAt (fun r ↦ B r i j) (dB i j) (Icc 0 b') t :=
      (hB_diff i j).hasDerivWithinAt
    have hdB_mul : dB * A t + B t * A' t = -(R t * A t) := by
      ext i j
      have hprod := hasDerivWithinAt_matrix_mul (A := B) (A' := fun _ ↦ dB) (B := A) (B' := A')
        hdB_has hAt i j
      have hEq : EqOn (fun r ↦ A' r i j) (fun r ↦ (B r * A r) i j) (Icc 0 b') :=
        fun r hr ↦ by dsimp only; rw [hB_mul r hr]
      have h1 := hprod.congr hEq (hEq ht)
      exact (h1.derivWithin (uniqueDiffOn_Icc hb'_pos t ht)).symm.trans
        ((hA't i j).derivWithin (uniqueDiffOn_Icc hb'_pos t ht))
    have hdB_eq : dB = -R t - B t * B t := by
      calc dB = (dB * A t) * inv2 (A t) := by
            rw [Matrix.mul_assoc, self_mul_inv2 (hdet_ne t ht), Matrix.mul_one]
        _ = (-(R t * A t) - B t * A' t) * inv2 (A t) := by
            rw [show dB * A t = -(R t * A t) - B t * A' t by
              exact eq_sub_of_add_eq hdB_mul]
        _ = -(R t * (A t * inv2 (A t))) - B t * (A' t * inv2 (A t)) := by
            rw [Matrix.sub_mul, Matrix.neg_mul, Matrix.mul_assoc, Matrix.mul_assoc]
        _ = -R t - B t * B t := by
            rw [self_mul_inv2 (hdet_ne t ht), Matrix.mul_one]
    intro i j
    rw [← hdB_eq]
    exact hdB_has i j
  -- Step 4: Scalar Raychaudhuri inequality for `θ t := (B t).trace`.
  let θ : ℝ → ℝ := fun t ↦ (B t).trace
  have hθ_0 : θ 0 = θ₀ := by dsimp only [θ, θ₀]; rw [hB0]
  have hθ_deriv : ∀ t ∈ Icc (0 : ℝ) b',
      HasDerivWithinAt θ (-(R t).trace - (B t * B t).trace) (Icc 0 b') t := by
    intro t ht
    have hEq : θ = fun r ↦ B r 0 0 + B r 1 1 := by
      funext r; simp [θ, Matrix.trace, Matrix.diag_apply, Fin.sum_univ_two]
    rw [hEq]
    refine ((hB_deriv t ht 0 0).add (hB_deriv t ht 1 1)).congr_deriv ?_
    simp only [Matrix.trace, Matrix.diag_apply, Fin.sum_univ_two, Matrix.sub_apply,
      Matrix.neg_apply]
    ring
  have hθ_ineq : ∀ t ∈ Icc (0 : ℝ) b', -(R t).trace - (B t * B t).trace ≤ -(θ t) ^ 2 / 2 := by
    intro t ht
    have hR := hR_tr t (hsub ht)
    have hsym : B t 1 0 = B t 0 1 :=
      congrArg (fun M : Matrix (Fin 2) (Fin 2) ℝ ↦ M 0 1) (hB_symm t ht)
    have htr_sq : (B t * B t).trace =
        (B t 0 0) ^ 2 + 2 * (B t 0 1) ^ 2 + (B t 1 1) ^ 2 := by
      simp only [Matrix.trace, Matrix.diag_apply, Matrix.mul_apply, Fin.sum_univ_two, hsym]
      ring
    have htr : θ t = B t 0 0 + B t 1 1 := by
      simp [θ, Matrix.trace, Matrix.diag_apply, Fin.sum_univ_two]
    rw [htr_sq, htr]
    nlinarith [sq_nonneg (B t 0 0 - B t 1 1), sq_nonneg (B t 0 1)]
  -- Since `θ' ≤ 0` on `[0, b']`, `θ t ≤ θ 0 = θ₀ < 0` for all `t ∈ [0, b']`.
  have hθ_neg : ∀ t ∈ Icc (0 : ℝ) b', θ t < 0 := by
    intro t ht
    rcases eq_or_lt_of_le ht.1 with rfl | ht_pos
    · rwa [hθ_0]
    · have hcont : ContinuousOn θ (Icc 0 t) :=
        fun r hr ↦ ((hθ_deriv r ⟨hr.1, hr.2.trans ht.2⟩).continuousWithinAt).mono
          (Icc_subset_Icc le_rfl ht.2)
      have hdiff : DifferentiableOn ℝ θ (Ioo 0 t) := fun r hr ↦
        ((hθ_deriv r ⟨hr.1.le, hr.2.le.trans ht.2⟩).differentiableWithinAt).mono
          (Ioo_subset_Icc_self.trans (Icc_subset_Icc le_rfl ht.2))
      obtain ⟨c, hc, hmv⟩ := exists_deriv_eq_slope θ ht_pos hcont hdiff
      have hc_mem : c ∈ Icc (0 : ℝ) b' := ⟨hc.1.le, hc.2.le.trans ht.2⟩
      have hcd : deriv θ c = -(R c).trace - (B c * B c).trace :=
        ((hθ_deriv c hc_mem).hasDerivAt (Icc_mem_nhds hc.1 (hc.2.trans_le ht.2))).deriv
      have hle0 : deriv θ c ≤ 0 := by
        rw [hcd]
        linarith [hθ_ineq c hc_mem, sq_nonneg (θ c)]
      rw [hmv, div_le_iff₀ (sub_pos.mpr ht_pos), zero_mul, hθ_0] at hle0
      linarith [hθ0]
  -- Step 5: Differentiate `ψ t := (θ t)⁻¹` on `[0, b']`: `ψ' t ≥ 1/2`, contradicting `ψ b' < 0`.
  let ψ : ℝ → ℝ := fun t ↦ (θ t)⁻¹
  have hψ_deriv : ∀ t ∈ Icc (0 : ℝ) b',
      HasDerivWithinAt ψ (-(-(R t).trace - (B t * B t).trace) / (θ t) ^ 2) (Icc 0 b') t :=
    fun t ht ↦ (hθ_deriv t ht).inv (hθ_neg t ht).ne
  have hψ_cont : ContinuousOn ψ (Icc 0 b') := fun t ht ↦ (hψ_deriv t ht).continuousWithinAt
  have hψ_diff : DifferentiableOn ℝ ψ (Ioo 0 b') :=
    fun t ht ↦ (hψ_deriv t (Ioo_subset_Icc_self ht)).differentiableWithinAt.mono Ioo_subset_Icc_self
  obtain ⟨c, hc, hmv⟩ := exists_deriv_eq_slope ψ hb'_pos hψ_cont hψ_diff
  have hc_mem : c ∈ Icc (0 : ℝ) b' := Ioo_subset_Icc_self hc
  have hcd : deriv ψ c = -(-(R c).trace - (B c * B c).trace) / (θ c) ^ 2 :=
    ((hψ_deriv c hc_mem).hasDerivAt (Icc_mem_nhds hc.1 hc.2)).deriv
  have hge_half : (1 : ℝ) / 2 ≤ deriv ψ c := by
    rw [hcd, le_div_iff₀ (sq_pos_of_ne_zero (hθ_neg c hc_mem).ne)]
    linarith [hθ_ineq c hc_mem]
  rw [hmv, le_div_iff₀ (sub_pos.mpr hb'_pos), sub_zero] at hge_half
  have hψb'_neg : ψ b' < 0 := inv_lt_zero.mpr (hθ_neg b' ⟨hb'_pos.le, le_rfl⟩)
  have hψ0 : ψ 0 = θ₀⁻¹ := by dsimp only [ψ]; rw [hθ_0]
  have hcalc : θ₀⁻¹ + (1 / 2) * b' > 0 := by
    have h1 : 2 / (-θ₀) < b' := hb'_gt
    have hneg : 0 < -θ₀ := neg_pos.mpr hθ0
    have h2 : 2 < b' * (-θ₀) := (div_lt_iff₀ hneg).mp h1
    have h3 : -θ₀⁻¹ = (-θ₀)⁻¹ := by rw [inv_neg]
    have h4 : (-θ₀)⁻¹ < (1 / 2) * b' := by
      rw [inv_lt_iff_one_lt_mul₀ hneg]
      linarith
    linarith
  linarith

/-- **Non-vanishing derivative at a focal point of a 2×2 Jacobi matrix ODE.**
If `A, A', R` solve `A'' = -R A` on `[0, b]` with `R` continuous on `[0, b]`, `A 0 = 1`,
`t₁ ∈ [0, b]`, `v : Fin 2 → ℝ` is nonzero, and `A t₁ *ᵥ v = 0`, then `A' t₁ *ᵥ v ≠ 0`. -/
theorem mulVec_deriv_ne_zero_of_jacobi_matrix {b : ℝ}
    {A A' R : ℝ → Matrix (Fin 2) (Fin 2) ℝ}
    (hA : ∀ t ∈ Icc (0 : ℝ) b, ∀ i j, HasDerivWithinAt (fun r ↦ A r i j) (A' t i j) (Icc 0 b) t)
    (hA' : ∀ t ∈ Icc (0 : ℝ) b, ∀ i j,
      HasDerivWithinAt (fun r ↦ A' r i j) (-(R t * A t) i j) (Icc 0 b) t)
    (hR_cont : ∀ i j, ContinuousOn (fun r ↦ R r i j) (Icc 0 b))
    (hA0 : A 0 = 1)
    {t₁ : ℝ} (ht₁ : t₁ ∈ Icc (0 : ℝ) b)
    {v : Fin 2 → ℝ} (hv : v ≠ 0) (hAv : A t₁ *ᵥ v = 0) :
    A' t₁ *ᵥ v ≠ 0 := by
  intro hA'v
  -- Define `x(t) := A t *ᵥ v`, `y(t) := A' t *ᵥ v`, and use Grönwall / `norm_le` on
  -- `E(t) := ‖x t‖^2 + ‖y t‖^2` (even simpler than global ODE extension: 15 lines of `exp`).
  let x : ℝ → Fin 2 → ℝ := fun t ↦ A t *ᵥ v
  let y : ℝ → Fin 2 → ℝ := fun t ↦ A' t *ᵥ v
  have hx_d : ∀ t ∈ Icc (0 : ℝ) b, ∀ i, HasDerivWithinAt (fun r ↦ x r i) (y t i) (Icc 0 b) t := by
    intro t ht i
    have hEq : (fun r ↦ x r i) = fun r ↦ A r i 0 * v 0 + A r i 1 * v 1 := by
      funext r; simp [x, Matrix.mulVec, dotProduct, Fin.sum_univ_two]
    rw [hEq]
    refine (((hA t ht i 0).mul_const (v 0)).add ((hA t ht i 1).mul_const (v 1))).congr_deriv ?_
    simp [y, Matrix.mulVec, dotProduct, Fin.sum_univ_two]
  have hy_d : ∀ t ∈ Icc (0 : ℝ) b, ∀ i,
      HasDerivWithinAt (fun r ↦ y r i) (-(R t *ᵥ x t) i) (Icc 0 b) t := by
    intro t ht i
    have hEq : (fun r ↦ y r i) = fun r ↦ A' r i 0 * v 0 + A' r i 1 * v 1 := by
      funext r; simp [y, Matrix.mulVec, dotProduct, Fin.sum_univ_two]
    rw [hEq]
    refine (((hA' t ht i 0).mul_const (v 0)).add ((hA' t ht i 1).mul_const (v 1))).congr_deriv ?_
    simp only [x, Matrix.mulVec, dotProduct, Matrix.mul_apply, Fin.sum_univ_two]
    ring
  -- Bound `|R t i j| ≤ M` on compact `[0, b]`.
  have hR_bd : ∃ M : ℝ, 0 ≤ M ∧ ∀ t ∈ Icc (0 : ℝ) b, ∀ i j, |R t i j| ≤ M := by
    have hM (i j : Fin 2) : ∃ C : ℝ, ∀ t ∈ Icc (0 : ℝ) b, |R t i j| ≤ C := by
      obtain ⟨C, hC⟩ := isCompact_Icc.exists_bound_of_continuousOn (hR_cont i j)
      exact ⟨C, fun t ht ↦ by simpa [Real.norm_eq_abs] using hC t ht⟩
    choose C hC using hM
    refine ⟨max 0 (max (max (C 0 0) (C 0 1)) (max (C 1 0) (C 1 1))), le_max_left _ _, fun t ht i j ↦
      ?_⟩
    fin_cases i <;> fin_cases j
    · exact (hC 0 0 t ht).trans
        ((le_max_left _ _).trans ((le_max_left _ _).trans (le_max_right _ _)))
    · exact (hC 0 1 t ht).trans
        ((le_max_right _ _).trans ((le_max_left _ _).trans (le_max_right _ _)))
    · exact (hC 1 0 t ht).trans
        ((le_max_left _ _).trans ((le_max_right _ _).trans (le_max_right _ _)))
    · exact (hC 1 1 t ht).trans
        ((le_max_right _ _).trans ((le_max_right _ _).trans (le_max_right _ _)))
  obtain ⟨M, hM0, hRM⟩ := hR_bd
  -- Energy `E(t) := x₀² + x₁² + y₀² + y₁²` satisfies `|E'(t)| ≤ K * E(t)` with `K := 2 + 4 * M`.
  let Efun : ℝ → ℝ := fun t ↦ (x t 0) ^ 2 + (x t 1) ^ 2 + (y t 0) ^ 2 + (y t 1) ^ 2
  set K : ℝ := 2 + 4 * M
  have hK_pos : 0 < K := by linarith
  have hE_d : ∀ t ∈ Icc (0 : ℝ) b,
      HasDerivWithinAt Efun
        (2 * (x t 0 * y t 0 + x t 1 * y t 1) -
          2 * (y t 0 * (R t *ᵥ x t) 0 + y t 1 * (R t *ᵥ x t) 1)) (Icc 0 b) t := by
    intro t ht
    have h0 := (hx_d t ht 0).pow 2
    have h1 := (hx_d t ht 1).pow 2
    have h2 := (hy_d t ht 0).pow 2
    have h3 := (hy_d t ht 1).pow 2
    refine (((h0.add h1).add h2).add h3).congr_deriv ?_
    ring
  have hE_bound : ∀ t ∈ Icc (0 : ℝ) b,
      -(K * Efun t) ≤
        2 * (x t 0 * y t 0 + x t 1 * y t 1) -
          2 * (y t 0 * (R t *ᵥ x t) 0 + y t 1 * (R t *ᵥ x t) 1) := by
    intro t ht
    have hxy0 : -((x t 0) ^ 2 + (y t 0) ^ 2) ≤ 2 * (x t 0 * y t 0) := by
      nlinarith [sq_nonneg (x t 0 + y t 0)]
    have hxy1 : -((x t 1) ^ 2 + (y t 1) ^ 2) ≤ 2 * (x t 1 * y t 1) := by
      nlinarith [sq_nonneg (x t 1 + y t 1)]
    have hterm (i j : Fin 2) : -2 * M * ((y t i) ^ 2 + (x t j) ^ 2) ≤
      -2 * (y t i * (R t i j * x t j)) := by
      have habs : |y t i * (R t i j * x t j)| ≤ M * (|y t i| * |x t j|) := by
        rw [abs_mul, abs_mul]
        have h1 : |R t i j| * |x t j| ≤ M * |x t j| :=
          mul_le_mul_of_nonneg_right (hRM t ht i j) (abs_nonneg _)
        have h2 := mul_le_mul_of_nonneg_left h1 (abs_nonneg (y t i))
        nlinarith
      have hsq : 2 * (|y t i| * |x t j|) ≤ (y t i) ^ 2 + (x t j) ^ 2 := by
        nlinarith [sq_nonneg (|y t i| - |x t j|), sq_abs (y t i), sq_abs (x t j)]
      have hle := le_abs_self (y t i * (R t i j * x t j))
      nlinarith
    have hR0 : (R t *ᵥ x t) 0 = R t 0 0 * x t 0 + R t 0 1 * x t 1 := by
      simp [Matrix.mulVec, dotProduct, Fin.sum_univ_two]
    have hR1 : (R t *ᵥ x t) 1 = R t 1 0 * x t 0 + R t 1 1 * x t 1 := by
      simp [Matrix.mulVec, dotProduct, Fin.sum_univ_two]
    rw [hR0, hR1]
    dsimp only [Efun, K]
    have h00 := hterm 0 0
    have h01 := hterm 0 1
    have h10 := hterm 1 0
    have h11 := hterm 1 1
    nlinarith [sq_nonneg (x t 0), sq_nonneg (x t 1), sq_nonneg (y t 0), sq_nonneg (y t 1)]
  -- Consider `F(t) := Real.exp (K * t) * Efun t` on `[0, t₁]`: `F'(t) ≥ 0`, `F(t₁) = 0`, `F(0) >
  -- 0`.
  have hE_t1 : Efun t₁ = 0 := by simp [Efun, x, y, hAv, hA'v]
  have hE_0 : 0 < Efun 0 := by
    have hx0 : x 0 = v := by simp [x, hA0]
    dsimp only [Efun]
    rw [hx0]
    have hne : v 0 ≠ 0 ∨ v 1 ≠ 0 := by
      by_contra hall; push Not at hall
      exact hv (funext fun i ↦ by fin_cases i <;> [exact hall.1; exact hall.2])
    rcases hne with h0 | h1
    · nlinarith [sq_pos_of_ne_zero h0, sq_nonneg (v 1), sq_nonneg (y 0 0), sq_nonneg (y 0 1)]
    · nlinarith [sq_pos_of_ne_zero h1, sq_nonneg (v 0), sq_nonneg (y 0 0), sq_nonneg (y 0 1)]
  rcases eq_or_lt_of_le ht₁.1 with ht1_0 | ht1_pos
  · rw [← ht1_0] at hE_t1; linarith
  · let F : ℝ → ℝ := fun t ↦ Real.exp (K * t) * Efun t
    have hF_d : ∀ t ∈ Icc (0 : ℝ) t₁,
        HasDerivWithinAt F
          (Real.exp (K * t) *
            (K * Efun t + (2 * (x t 0 * y t 0 + x t 1 * y t 1) -
              2 * (y t 0 * (R t *ᵥ x t) 0 + y t 1 * (R t *ᵥ x t) 1)))) (Icc 0 t₁) t := by
      intro t ht
      have hsub : Icc (0 : ℝ) t₁ ⊆ Icc (0 : ℝ) b := Icc_subset_Icc le_rfl ht₁.2
      have hexp : HasDerivWithinAt (fun r ↦ Real.exp (K * r)) (Real.exp (K * t) * K) (Icc 0 t₁) t :=
        by
        have h1 : HasDerivAt (fun r ↦ K * r) K t := by simpa using (hasDerivAt_id t).const_mul K
        exact (h1.exp).hasDerivWithinAt
      refine (hexp.mul ((hE_d t (hsub ht)).mono hsub)).congr_deriv ?_
      ring
    have hF_cont : ContinuousOn F (Icc 0 t₁) := fun t ht ↦ (hF_d t ht).continuousWithinAt
    have hF_diff : DifferentiableOn ℝ F (Ioo 0 t₁) :=
      fun t ht ↦ (hF_d t (Ioo_subset_Icc_self ht)).differentiableWithinAt.mono Ioo_subset_Icc_self
    obtain ⟨c, hc, hmv⟩ := exists_deriv_eq_slope F ht1_pos hF_cont hF_diff
    have hc_mem : c ∈ Icc (0 : ℝ) b := ⟨hc.1.le, hc.2.le.trans ht₁.2⟩
    have hcd : deriv F c = Real.exp (K * c) *
        (K * Efun c + (2 * (x c 0 * y c 0 + x c 1 * y c 1) -
          2 * (y c 0 * (R c *ᵥ x c) 0 + y c 1 * (R c *ᵥ x c) 1))) :=
      ((hF_d c (Ioo_subset_Icc_self hc)).hasDerivAt (Icc_mem_nhds hc.1 hc.2)).deriv
    have hge0 : 0 ≤ deriv F c := by
      rw [hcd]
      exact mul_nonneg (Real.exp_pos _).le (by linarith [hE_bound c hc_mem])
    rw [hmv, le_div_iff₀ (sub_pos.mpr ht1_pos), zero_mul] at hge0
    have hF_t1 : F t₁ = 0 := by simp [F, hE_t1]
    have hF_0 : 0 < F 0 := by simpa [F] using hE_0
    linarith

/-! ### Pair symmetry of Riemann curvature and `HasDerivWithinAt` metric product rule -/

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  (S : Spacetime I M)

/-- Additivity of `curvInCoord` in its third vector slot. -/
theorem curvInCoord_add₃ [T2Space M] [I.Boundaryless] {q : M} {z : E}
    (hz : z ∈ (extChartAt I q).target) (u v w₁ w₂ : E) :
    S.curvInCoord q z u v (w₁ + w₂) = S.curvInCoord q z u v w₁ + S.curvInCoord q z u v w₂ := by
  have hopen := isOpen_extChartAt_target (I := I) q
  have hdiff (a w : E) : DifferentiableAt ℝ (fun z' ↦ S.christoffel q z' a w) z :=
    ((((S.contDiffOn_christoffel q).clm_apply (contDiffOn_const (c := a))).clm_apply
      (contDiffOn_const (c := w))).contDiffAt (hopen.mem_nhds hz)).differentiableAt (by simp)
  have hsum (a : E) : (fun z' ↦ S.christoffel q z' a (w₁ + w₂)) =
      (fun z' ↦ S.christoffel q z' a w₁) + (fun z' ↦ S.christoffel q z' a w₂) := by
    funext z'; simp
  dsimp only [curvInCoord]
  rw [hsum v, hsum u, fderiv_add (hdiff v w₁) (hdiff v w₂), fderiv_add (hdiff u w₁) (hdiff u w₂)]
  simp only [map_add, add_apply]
  abel

/-- Additivity of `S.connection.extendCurvature` in its third vector slot. -/
theorem extendCurvature_add₃ [T2Space M] [I.Boundaryless] (x : M) (u v w₁ w₂ : TangentSpace I x) :
    S.connection.extendCurvature x u v (w₁ + w₂) =
      S.connection.extendCurvature x u v w₁ + S.connection.extendCurvature x u v w₂ := by
  set e := trivializationAt E (TangentSpace I) x
  have hxbase : x ∈ e.baseSet := FiberBundle.mem_baseSet_trivializationAt' x
  apply (e.continuousLinearEquivAt ℝ x hxbase).injective
  simp only [Trivialization.coe_continuousLinearEquivAt_eq e hxbase, map_add]
  dsimp only [e]
  rw [S.triv_extendCurvature_eq_curvInCoord, S.triv_extendCurvature_eq_curvInCoord,
    S.triv_extendCurvature_eq_curvInCoord, map_add]
  exact S.curvInCoord_add₃ (mem_extChartAt_target x) _ _ _ _

/-- First Bianchi identity for `S.connection.extendCurvature`. -/
theorem extendCurvature_bianchi [T2Space M] [I.Boundaryless] (x : M)
    (u v w : TangentSpace I x) :
    S.connection.extendCurvature x u v w + S.connection.extendCurvature x v w u +
      S.connection.extendCurvature x w u v = 0 := by
  set e := trivializationAt E (TangentSpace I) x
  have hxbase : x ∈ e.baseSet := FiberBundle.mem_baseSet_trivializationAt' x
  apply (e.continuousLinearEquivAt ℝ x hxbase).injective
  simp only [Trivialization.coe_continuousLinearEquivAt_eq e hxbase, map_add, map_zero]
  dsimp only [e]
  rw [S.triv_extendCurvature_eq_curvInCoord, S.triv_extendCurvature_eq_curvInCoord,
    S.triv_extendCurvature_eq_curvInCoord]
  exact S.curvInCoord_bianchi _ _ _

/-- Metric antisymmetry of Riemann curvature in the last two slots:
`g_x(R(u, v) w, z) = -g_x(R(u, v) z, w)`. -/
theorem g_extendCurvature_antisymm₃₄ [T2Space M] [I.Boundaryless] (x : M)
    (u v w z : TangentSpace I x) :
    S.g x (S.connection.extendCurvature x u v w) z =
      -S.g x (S.connection.extendCurvature x u v z) w := by
  have h := S.g_extendCurvature_self x u v (w + z)
  simp only [S.extendCurvature_add₃, map_add, add_apply, S.g_extendCurvature_self] at h
  linarith

/-- **Pair symmetry of Riemann curvature:** `g_x(R(u, v) w, z) = g_x(R(w, z) u, v)`. -/
theorem g_extendCurvature_pair_symm [T2Space M] [I.Boundaryless] (x : M)
    (u v w z : TangentSpace I x) :
    S.g x (S.connection.extendCurvature x u v w) z =
      S.g x (S.connection.extendCurvature x w z u) v := by
  let Q (a b c d : TangentSpace I x) : ℝ := S.g x (S.connection.extendCurvature x a b c) d
  have h12 (a b c d) : Q a b c d = -Q b a c d := by
    dsimp only [Q]; rw [S.connection.extendCurvature_antisymm, map_neg, neg_apply]
  have h34 (a b c d) : Q a b c d = -Q a b d c := S.g_extendCurvature_antisymm₃₄ x a b c d
  have hB (a b c d) : Q a b c d + Q b c a d + Q c a b d = 0 := by
    dsimp only [Q]
    have h := congrArg (fun ξ ↦ S.g x ξ d) (S.extendCurvature_bianchi x a b c)
    simpa [map_add, add_apply] using h
  have b1 := hB u v w z
  have b2 := hB v w z u
  have b3 := hB w z u v
  have b4 := hB z u v w
  have e1 : Q v w u z = -Q v w z u := h34 v w u z
  have e2 : Q z u w v = -Q z u v w := h34 z u w v
  have e3 : Q w u v z = Q u w z v := by rw [h12 w u v z, h34 u w v z, neg_neg]
  have e4 : Q z v w u = Q v z u w := by rw [h12 z v w u, h34 v z w u, neg_neg]
  have e5 : Q w z v u = -Q w z u v := h34 w z v u
  have e6 : Q u v z w = -Q u v w z := h34 u v z w
  change Q u v w z = Q w z u v
  linarith

/-- **Symmetry of the tidal curvature operator:** `g_x(R(u, k) k, w) = g_x(R(w, k) k, u)`. -/
theorem g_extendCurvature_tidal_symm [T2Space M] [I.Boundaryless] (x : M)
    (u w k : TangentSpace I x) :
    S.g x (S.connection.extendCurvature x u k k) w =
      S.g x (S.connection.extendCurvature x w k k) u := by
  rw [S.g_extendCurvature_pair_symm x u k k w,
    S.connection.extendCurvature_antisymm x k w u, map_neg, neg_apply,
    S.g_extendCurvature_antisymm₃₄ x w k u k, neg_neg]

/-- **`HasDerivWithinAt` Levi-Civita product rule for `S.metricInCoord`.** -/
theorem hasDerivWithinAt_metricInCoord [I.Boundaryless] {q : M} {s : Set ℝ} {t₀ : ℝ} {z₀ : E}
    (hz₀ : z₀ ∈ (extChartAt I q).target)
    {α u w : ℝ → E} {α' u' w' : E}
    (hα0 : α t₀ = z₀)
    (hα : HasDerivWithinAt α α' s t₀)
    (hu : HasDerivWithinAt u u' s t₀)
    (hw : HasDerivWithinAt w w' s t₀) :
    HasDerivWithinAt (fun t ↦ S.metricInCoord q (α t) (u t) (w t))
      (S.metricInCoord q z₀ (u' + S.christoffel q z₀ α' (u t₀)) (w t₀) +
        S.metricInCoord q z₀ (u t₀) (w' + S.christoffel q z₀ α' (w t₀))) s t₀ := by
  let bas := Module.finBasis ℝ E
  have hexp (z a b : E) : S.metricInCoord q z a b =
      ∑ i, ∑ j, (bas.repr a i * bas.repr b j) * S.metricInCoord q z (bas i) (bas j) := by
    conv_lhs => rw [← bas.sum_repr a, ← bas.sum_repr b]
    simp only [map_sum, map_smul, FunLike.coe_sum, FunLike.coe_smul, Finset.sum_apply,
      Pi.smul_apply, smul_eq_mul, Finset.mul_sum]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ by ring
  have hEq : (fun t ↦ S.metricInCoord q (α t) (u t) (w t)) =
      fun t ↦ ∑ i, ∑ j, (bas.repr (u t) i * bas.repr (w t) j) *
        S.metricInCoord q (α t) (bas i) (bas j) := funext fun t ↦ hexp _ _ _
  rw [hEq]
  have hterm (i j) : HasDerivWithinAt
      (fun t ↦ (bas.repr (u t) i * bas.repr (w t) j) * S.metricInCoord q (α t) (bas i) (bas j))
      ((bas.repr u' i * bas.repr (w t₀) j + bas.repr (u t₀) i * bas.repr w' j) *
          S.metricInCoord q z₀ (bas i) (bas j) +
        (bas.repr (u t₀) i * bas.repr (w t₀) j) *
          (S.metricInCoord q z₀ (S.christoffel q z₀ α' (bas i)) (bas j) +
            S.metricInCoord q z₀ (bas i) (S.christoffel q z₀ α' (bas j)))) s t₀ := by
    have hui :=
      (LinearMap.toContinuousLinearMap (bas.coord i)).hasFDerivAt.comp_hasDerivWithinAt t₀ hu
    have hwj :=
      (LinearMap.toContinuousLinearMap (bas.coord j)).hasFDerivAt.comp_hasDerivWithinAt t₀ hw
    have hg_fd : HasFDerivAt (fun z ↦ S.metricInCoord q z (bas i) (bas j))
        (fderiv ℝ (fun z ↦ S.metricInCoord q z (bas i) (bas j)) z₀) z₀ :=
      (((((S.contDiffOn_metricInCoord q).clm_apply contDiffOn_const).clm_apply
        contDiffOn_const).contDiffAt
        ((isOpen_extChartAt_target q).mem_nhds hz₀)).differentiableAt (by simp)).hasFDerivAt
    have hg := (hα0.symm ▸ hg_fd).comp_hasDerivWithinAt t₀ hα
    rw [hα0, S.fderiv_metricInCoord hz₀ α' (bas i) (bas j)] at hg
    have hprod : HasDerivWithinAt
        (fun t ↦ (bas.repr (u t) i * bas.repr (w t) j) * S.metricInCoord q (α t) (bas i) (bas j))
        (((bas.repr u' i * bas.repr (w t₀) j + bas.repr (u t₀) i * bas.repr w' j) *
            S.metricInCoord q (α t₀) (bas i) (bas j)) +
          (bas.repr (u t₀) i * bas.repr (w t₀) j) *
            (S.metricInCoord q z₀ (S.christoffel q z₀ α' (bas i)) (bas j) +
              S.metricInCoord q z₀ (bas i) (S.christoffel q z₀ α' (bas j)))) s t₀ :=
      (hui.mul hwj).mul hg
    rwa [hα0] at hprod
  have hsum := HasDerivWithinAt.fun_sum (u := Finset.univ) fun i _ ↦
    HasDerivWithinAt.fun_sum (u := Finset.univ) fun j _ ↦ hterm i j
  refine hsum.congr_deriv ?_
  have hgam1 : S.metricInCoord q z₀ (S.christoffel q z₀ α' (u t₀)) (w t₀) =
      ∑ i, ∑ j, (bas.repr (u t₀) i * bas.repr (w t₀) j) *
        S.metricInCoord q z₀ (S.christoffel q z₀ α' (bas i)) (bas j) := by
    conv_lhs => rw [← bas.sum_repr (u t₀), ← bas.sum_repr (w t₀)]
    simp only [map_sum, map_smul, FunLike.coe_sum, FunLike.coe_smul, Finset.sum_apply,
      Pi.smul_apply, smul_eq_mul, Finset.mul_sum]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ by ring
  have hgam2 : S.metricInCoord q z₀ (u t₀) (S.christoffel q z₀ α' (w t₀)) =
      ∑ i, ∑ j, (bas.repr (u t₀) i * bas.repr (w t₀) j) *
        S.metricInCoord q z₀ (bas i) (S.christoffel q z₀ α' (bas j)) := by
    conv_lhs => rw [← bas.sum_repr (u t₀), ← bas.sum_repr (w t₀)]
    simp only [map_sum, map_smul, FunLike.coe_sum, FunLike.coe_smul, Finset.sum_apply,
      Pi.smul_apply, smul_eq_mul, Finset.mul_sum]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ by ring
  rw [map_add, add_apply, map_add, hexp z₀ u' (w t₀), hexp z₀ (u t₀) w', hgam1, hgam2]
  simp_rw [← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ by ring

end Spacetime

end Lorentzian
