/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Analysis.InnerProductSpace.PiL2

/-!
# Refined Ritz vectors for quadratic eigenvalue problems

This module gives the non-strict form of (3.4) in Theorem 3.1 of Tsung-Ming Huang,
Zhongxiao Jia and Wen-Wei Lin, *On the Convergence of Ritz Pairs and Refined Ritz Vectors
for Quadratic Eigenvalue Problems* (arXiv:1109.6426v4), adapted from a prior
formalization of the paper in
`FormalizedPapers/LinearAlgebra/HuangJiaLin2015/RefinedRitzQEP/Main.lean`.
The block decomposition of the companion pencil is supplied as data.
-/

public noncomputable section

namespace ContinuousLinearMap

local notation "State" n:max => EuclideanSpace ℂ (Fin n)
local notation "Companion" n:max => WithLp 2 (State n × State n)
local notation "Complement" n:max => State (2 * n - 1)
local notation "Block" n:max => WithLp 2 (ℂ × Complement n)

private def onL2Product {n : ℕ}
    (f : State n × State n →L[ℂ] State n × State n) : Companion n →L[ℂ] Companion n :=
  let e := WithLp.prodContinuousLinearEquiv 2 ℂ (State n) (State n)
  e.symm.toContinuousLinearMap.comp (f.comp e.toContinuousLinearMap)

/-- The first operator of the companion pencil for the quadratic coefficients `D` and `K`.
Its blocks are `[[-D, -K], [I, 0]]`. -/
def quadraticCompanionA {n : ℕ} (D K : State n →L[ℂ] State n) :
    Companion n →L[ℂ] Companion n :=
  onL2Product
    ((-D.comp (fst ℂ (State n) (State n)) - K.comp (snd ℂ (State n) (State n))).prod
      (fst ℂ (State n) (State n)))

/-- The second operator of the companion pencil for the leading coefficient `M`.
Its blocks are `[[M, 0], [0, I]]`. -/
def quadraticCompanionB {n : ℕ} (M : State n →L[ℂ] State n) :
    Companion n →L[ℂ] Companion n :=
  onL2Product ((M.comp (fst ℂ (State n) (State n))).prod (snd ℂ (State n) (State n)))

/-- Application of the first companion operator in product coordinates:
`A (u, v) = (-D u - K v, u)`. -/
@[simp] theorem quadraticCompanionA_apply {n : ℕ} (D K : State n →L[ℂ] State n)
    (v : Companion n) : quadraticCompanionA D K v = WithLp.toLp 2 (-D v.fst - K v.snd, v.fst) := by
  unfold quadraticCompanionA onL2Product
  rfl

/-- Application of the second companion operator in product coordinates:
`B (u, v) = (M u, v)`. -/
@[simp] theorem quadraticCompanionB_apply {n : ℕ} (M : State n →L[ℂ] State n)
    (v : Companion n) : quadraticCompanionB M v = WithLp.toLp 2 (M v.fst, v.snd) := by
  unfold quadraticCompanionB onL2Product
  rfl

/-- The quadratic residual operator evaluated at the spectral parameter `μ`:
`Q (μ) x = μ² • M x + μ • D x + K x`. -/
def quadraticResidual {n : ℕ} (M D K : State n →L[ℂ] State n) (μ : ℂ) :
    State n →L[ℂ] State n :=
  μ ^ 2 • M + μ • D + K

/-- Application of the quadratic residual operator: `Q (μ) x = μ² • M x + μ • D x + K x`. -/
@[simp] theorem quadraticResidual_apply {n : ℕ} (M D K : State n →L[ℂ] State n)
    (μ : ℂ) (x : State n) : quadraticResidual M D K μ x = μ ^ 2 • M x + μ • D x + K x := by
  unfold quadraticResidual
  rfl

/-- The companion-pencil residual at `(μ • x, x)` has the same norm as the quadratic residual. -/
theorem norm_quadraticCompanion_sub_smul_apply {n : ℕ} (M D K : State n →L[ℂ] State n)
    (μ : ℂ) (x : State n) :
    ‖(quadraticCompanionA D K - μ • quadraticCompanionB M) (WithLp.toLp 2 (μ • x, x))‖ =
      ‖quadraticResidual M D K μ x‖ := by
  have h : (quadraticCompanionA D K - μ • quadraticCompanionB M)
        (WithLp.toLp 2 (μ • x, x)) = WithLp.toLp 2 (-quadraticResidual M D K μ x, 0) := by
    simp only [sub_apply, smul_apply, quadraticCompanionA_apply, quadraticCompanionB_apply,
      WithLp.toLp_fst, WithLp.toLp_snd, ← WithLp.toLp_smul, ← WithLp.toLp_sub]
    congr 1
    apply Prod.ext
    · change -D (μ • x) - K x - μ • M (μ • x) = -quadraticResidual M D K μ x
      rw [quadraticResidual_apply, map_smul, map_smul, pow_two]
      module
    · simp
  rw [h, WithLp.norm_toLp_fst, norm_neg]

private theorem norm_companion_pair {n : ℕ} (a : ℂ) (x : State n) :
    ‖WithLp.toLp 2 (a • x, x)‖ = Real.sqrt (1 + ‖a‖ ^ 2) * ‖x‖ := by
  apply (sq_eq_sq₀ (norm_nonneg _) (by positivity)).mp
  rw [WithLp.prod_norm_sq_eq_of_L2]
  simp only [WithLp.toLp_fst, WithLp.toLp_snd, norm_smul, mul_pow]
  rw [Real.sq_sqrt (by positivity)]
  ring

private theorem normalized_projection_bound {n : ℕ} (S : Submodule ℂ (State n)) (x : State n)
    (hx : ‖x‖ = 1) (hc : 0 < ‖S.starProjection x‖) :
    ‖S.starProjection x‖ * ‖x - (‖S.starProjection x‖ : ℂ)⁻¹ • S.starProjection x‖ ≤
      ‖x - S.starProjection x‖ := by
  let p := S.starProjection x
  let c := ‖p‖
  let q := (c : ℂ)⁻¹ • p
  change 0 < c at hc
  change c * ‖x - q‖ ≤ ‖x - p‖
  have hc_ne : (c : ℂ) ≠ 0 := by exact_mod_cast hc.ne'
  have hpq : (c : ℂ) • q = p := by simp [q, hc_ne, smul_smul]
  have hq_mem : q ∈ S := S.smul_mem _ (S.starProjection_apply_mem x)
  have hq_norm : ‖q‖ = 1 := by
    simp [q, c, norm_smul, hc.ne']
  have hd : x - q = (x - p) + ((c : ℂ) - 1) • q := by
    rw [sub_smul, hpq, one_smul]
    abel
  have hd_sq : ‖x - q‖ ^ 2 = ‖x - p‖ ^ 2 + (c - 1) ^ 2 := by
    rw [hd, sq, norm_add_sq_eq_norm_sq_add_norm_sq_of_inner_eq_zero (𝕜 := ℂ)]
    · rw [norm_smul, hq_norm, mul_one, ← Complex.ofReal_one, ← Complex.ofReal_sub,
        Complex.norm_real, Real.norm_eq_abs]
      simp [← sq, sq_abs]
    · rw [inner_smul_right, S.starProjection_inner_eq_zero x q hq_mem, mul_zero]
  have hpy := Submodule.norm_sq_eq_add_norm_sq_starProjection x S
  rw [Submodule.starProjection_orthogonal_val, hx] at hpy
  change (1 : ℝ) ^ 2 = c ^ 2 + ‖x - p‖ ^ 2 at hpy
  have hd_sq' : ‖x - q‖ ^ 2 = 2 * (1 - c) := by linarith only [hd_sq, hpy]
  apply (sq_le_sq₀ (by positivity) (norm_nonneg _)).mp
  rw [mul_pow, hd_sq']
  nlinarith only [hpy, mul_nonneg (sq_nonneg (1 - c)) (show 0 ≤ 2 * c + 1 by positivity)]

private theorem projection_distance_mul_separation_le {n : ℕ}
    (T : Companion n →L[ℂ] Companion n) (z : Companion n)
    (U V : Block n ≃ₗᵢ[ℂ] Companion n) (R : Complement n ≃L[ℂ] Complement n)
    (x : State n) (a₀ : ℂ)
    (hfirst : (U (WithLp.toLp 2 (1, 0))).snd = a₀ • x)
    (hblock : ∀ (a : ℂ) (u : Complement n), (V.symm (T (U (WithLp.toLp 2 (a, u))))).snd = R u)
    (hsep : 0 < ‖R.symm.toContinuousLinearMap‖⁻¹) :
    ‖z.snd - (ℂ ∙ x).starProjection z.snd‖ * ‖R.symm.toContinuousLinearMap‖⁻¹ ≤ ‖T z‖ := by
  let a := (U.symm z).fst
  let u := (U.symm z).snd
  have hz : U (WithLp.toLp 2 (a, u)) = z := U.apply_symm_apply z
  have hspan : (U (WithLp.toLp 2 (a, 0))).snd ∈ ℂ ∙ x := by
    have ha : (WithLp.toLp 2 (a, 0) : Block n) = a • WithLp.toLp 2 (1, 0) := by
      simp [← WithLp.toLp_smul]
    rw [ha, map_smul, WithLp.smul_snd, hfirst, smul_smul]
    exact Submodule.smul_mem _ _ (Submodule.mem_span_singleton_self x)
  have hd : ‖z.snd - (ℂ ∙ x).starProjection z.snd‖ ≤ ‖u‖ := by
    calc
      _ ≤ ‖z.snd - (U (WithLp.toLp 2 (a, 0))).snd‖ := by
        rw [← dist_eq_norm, Submodule.dist_starProjection_eq_infDist, ← dist_eq_norm]
        exact Metric.infDist_le_dist_of_mem hspan
      _ ≤ ‖z - U (WithLp.toLp 2 (a, 0))‖ := by
        simpa only [WithLp.sub_snd] using
          WithLp.norm_snd_le (State n) (z - U (WithLp.toLp 2 (a, 0)))
      _ = ‖u‖ := by
        have hdiff : z - U (WithLp.toLp 2 (a, 0)) = U (WithLp.toLp 2 (0, u)) := by
          calc
            _ = U (WithLp.toLp 2 (a, u)) - U (WithLp.toLp 2 (a, 0)) :=
              congrArg (· - U (WithLp.toLp 2 (a, 0))) hz.symm
            _ = _ := by rw [← map_sub, ← WithLp.toLp_sub]; simp
        rw [hdiff, U.norm_map, WithLp.norm_toLp_snd]
  have hu : (V.symm (T z)).snd = R u :=
    (congrArg (fun v => (V.symm (T v)).snd) hz).symm.trans (hblock a u)
  have hR : ‖R u‖ ≤ ‖T z‖ := by
    rw [← hu, ← V.symm.norm_map (T z)]
    exact WithLp.norm_snd_le ℂ _
  have hop := R.symm.toContinuousLinearMap.le_opNorm (R u)
  rw [ContinuousLinearEquiv.coe_coe, R.symm_apply_apply] at hop
  rw [← div_eq_mul_inv]
  exact (div_le_iff₀ (inv_pos.mp hsep)).mpr
    (hd.trans (hop.trans (by simpa [mul_comm] using
      mul_le_mul_of_nonneg_left hR (norm_nonneg R.symm.toContinuousLinearMap))))

/-- The refined Ritz bound (3.4) in orthogonal-projection form. Write `T` for
`quadraticCompanionA D K - μ • quadraticCompanionB M`. Then
`‖z - (ℂ ∙ x).starProjection z‖ ≤ Real.sqrt (1 + ‖lam‖ ^ 2) *
(‖lam - μ‖ * (‖quadraticCompanionB M‖ + ‖T‖) + ‖T‖ * ‖x - S.starProjection x‖) /
(‖S.starProjection x‖ * ‖R.symm.toContinuousLinearMap‖⁻¹)`,
where `‖S.starProjection x‖ > 0` is assumed, and
`‖R.symm.toContinuousLinearMap‖⁻¹ > 0` because the lower block `R` is invertible. The
normalized companion eigenvector determines the first
block of the supplied decomposition. If `z` has residual no larger than any unit vector in
the trial subspace `S`, this bound controls its distance from the eigenvector line. For a
unit `z` this distance is the sine of the angle with the line. -/
theorem refined_ritz_projection_bound {n : ℕ}
    (M D K : State n →L[ℂ] State n) (S : Submodule ℂ (State n))
    (lam μ α β : ℂ) (x z : State n)
    (U V : Block n ≃ₗᵢ[ℂ] Companion n) (s t : Complement n →L[ℂ] ℂ)
    (L N : Complement n →L[ℂ] Complement n) (R : Complement n ≃L[ℂ] Complement n)
    (heigen : quadraticCompanionA D K (WithLp.toLp 2 (lam • x, x)) =
      lam • quadraticCompanionB M (WithLp.toLp 2 (lam • x, x)))
    (hx : ‖x‖ = 1)
    (hfirst : U (WithLp.toLp 2 (1, 0)) =
      (Real.sqrt (1 + ‖lam‖ ^ 2) : ℂ)⁻¹ • WithLp.toLp 2 (lam • x, x))
    (hA : ∀ (a : ℂ) (u : Complement n),
      V.symm (quadraticCompanionA D K (U (WithLp.toLp 2 (a, u)))) =
        WithLp.toLp 2 (α * a + s u, L u))
    (hB : ∀ (a : ℂ) (u : Complement n),
      V.symm (quadraticCompanionB M (U (WithLp.toLp 2 (a, u)))) =
        WithLp.toLp 2 (β * a + t u, N u))
    (hR : R.toContinuousLinearMap = L - μ • N)
    (hrefined : ∀ y ∈ S, ‖y‖ = 1 → ‖quadraticResidual M D K μ z‖ ≤ ‖quadraticResidual M D K μ y‖)
    (hsep : 0 < ‖R.symm.toContinuousLinearMap‖⁻¹) (hcos : 0 < ‖S.starProjection x‖) :
    ‖z - (ℂ ∙ x).starProjection z‖ ≤
      Real.sqrt (1 + ‖lam‖ ^ 2) *
        (‖lam - μ‖ *
            (‖quadraticCompanionB M‖ + ‖quadraticCompanionA D K - μ • quadraticCompanionB M‖) +
          ‖quadraticCompanionA D K - μ • quadraticCompanionB M‖ * ‖x - S.starProjection x‖) /
        (‖S.starProjection x‖ * ‖R.symm.toContinuousLinearMap‖⁻¹) := by
  let c := ‖S.starProjection x‖
  let q := (c : ℂ)⁻¹ • S.starProjection x
  let r := Real.sqrt (1 + ‖lam‖ ^ 2)
  let T := quadraticCompanionA D K - μ • quadraticCompanionB M
  let v : Companion n := WithLp.toLp 2 (lam • x, x)
  let w : Companion n := WithLp.toLp 2 (μ • q, q)
  have hc_le : c ≤ 1 := hx ▸ S.norm_starProjection_apply_le x
  have hr : 1 ≤ r := Real.one_le_sqrt.mpr (le_add_of_nonneg_right (sq_nonneg _))
  have hq_mem : q ∈ S := S.smul_mem _ (S.starProjection_apply_mem x)
  have hq_norm : ‖q‖ = 1 := by
    simp [q, c, norm_smul, hcos.ne']
  have hq_dist : c * ‖x - q‖ ≤ ‖x - S.starProjection x‖ :=
    normalized_projection_bound S x hx hcos
  have hlower : ‖z - (ℂ ∙ x).starProjection z‖ * ‖R.symm.toContinuousLinearMap‖⁻¹ ≤
      ‖quadraticResidual M D K μ z‖ := by
    rw [← norm_quadraticCompanion_sub_smul_apply]
    refine projection_distance_mul_separation_le T (WithLp.toLp 2 (μ • z, z)) U V R x
      (r : ℂ)⁻¹ ?_ ?_ hsep
    · rw [hfirst]
      rfl
    · intro a u
      have hRu := congrArg (fun f : Complement n →L[ℂ] Complement n => f u) hR
      simp only [T, sub_apply, smul_apply, map_sub, map_smul, hA a u, hB a u,
        WithLp.sub_snd, WithLp.smul_snd, WithLp.toLp_snd]
      exact hRu.symm
  have hv : ‖v‖ = r := by rw [norm_companion_pair, hx, mul_one]
  have hTv : T v = (lam - μ) • quadraticCompanionB M v := by
    change quadraticCompanionA D K v = lam • quadraticCompanionB M v at heigen
    simp only [T, sub_apply, smul_apply, heigen, sub_smul]
  have hvw : v - w = WithLp.toLp 2 (lam • (x - q), x - q) +
      WithLp.toLp 2 ((lam - μ) • q, 0) := by
    rw [← WithLp.toLp_add, ← WithLp.toLp_sub]
    congr 1
    apply Prod.ext
    · simp only [Prod.fst_sub, Prod.fst_add, sub_smul, smul_sub]
      module
    · simp
  have hdist : ‖v - w‖ ≤ r * ‖x - q‖ + ‖lam - μ‖ := by
    rw [hvw]
    refine (norm_add_le _ _).trans_eq ?_
    rw [norm_companion_pair, WithLp.norm_toLp_fst, norm_smul, hq_norm, mul_one]
  have hTw : ‖T w‖ ≤ ‖lam - μ‖ * (‖quadraticCompanionB M‖ * r) +
      ‖T‖ * (r * ‖x - q‖ + ‖lam - μ‖) := by
    calc
      ‖T w‖ = ‖T v - T (v - w)‖ := by rw [T.map_sub, sub_sub_cancel]
      _ ≤ ‖T v‖ + ‖T (v - w)‖ := norm_sub_le _ _
      _ ≤ _ := by
        rw [hTv, norm_smul]
        refine add_le_add (mul_le_mul_of_nonneg_left ?_ (norm_nonneg _)) ?_
        · simpa only [hv] using (quadraticCompanionB M).le_opNorm v
        · exact (T.le_opNorm _).trans (mul_le_mul_of_nonneg_left hdist (norm_nonneg T))
  have hres := hlower.trans ((hrefined q hq_mem hq_norm).trans
    ((norm_quadraticCompanion_sub_smul_apply M D K μ q).symm.le.trans hTw))
  apply (le_div_iff₀ (mul_pos hcos hsep)).mpr
  change _ * (c * _) ≤ r * (‖lam - μ‖ * (‖quadraticCompanionB M‖ + ‖T‖) + _)
  calc
    _ = (‖z - (ℂ ∙ x).starProjection z‖ * ‖R.symm.toContinuousLinearMap‖⁻¹) * c := by ring
    _ ≤ (‖lam - μ‖ * (‖quadraticCompanionB M‖ * r) + ‖T‖ * (r * ‖x - q‖ + ‖lam - μ‖)) * c :=
      mul_le_mul_of_nonneg_right hres (norm_nonneg _)
    _ = r * (‖lam - μ‖ * ‖quadraticCompanionB M‖ * c + ‖T‖ * (c * ‖x - q‖)) +
        ‖T‖ * ‖lam - μ‖ * c := by ring
    _ ≤ r * (‖lam - μ‖ * ‖quadraticCompanionB M‖ + ‖T‖ * ‖x - S.starProjection x‖) +
        ‖T‖ * ‖lam - μ‖ * r := by
      have hmass : ‖lam - μ‖ * ‖quadraticCompanionB M‖ * c ≤
          ‖lam - μ‖ * ‖quadraticCompanionB M‖ := mul_le_of_le_one_right (by positivity) hc_le
      have hperturb := mul_le_mul_of_nonneg_left hq_dist (norm_nonneg T)
      exact add_le_add (mul_le_mul_of_nonneg_left (add_le_add hmass hperturb) (by positivity))
        (mul_le_mul_of_nonneg_left (hc_le.trans hr) (by positivity))
    _ = _ := by ring

end ContinuousLinearMap
