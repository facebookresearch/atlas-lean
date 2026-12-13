/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import CSLibExt.MachineLearning.Sequence.KalmanFilter
public import Mathlib.Analysis.CStarAlgebra.Matrix
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Probability.Moments.Covariance

/-!
# Learning-rate trade-off in averaged adaptive Kalman encoding estimation

The definitions `WantedExt.Biology.AdaptiveKalmanLearningRateWanted.kappa`,
`WantedExt.Biology.AdaptiveKalmanLearningRateWanted.errorVariance`,
`WantedExt.Biology.AdaptiveKalmanLearningRateWanted.meanFactor`,
`WantedExt.Biology.AdaptiveKalmanLearningRateWanted.averagedObservation`,
`WantedExt.Biology.AdaptiveKalmanLearningRateWanted.posteriorCovariance`,
`WantedExt.Biology.AdaptiveKalmanLearningRateWanted.steadyErrorCovariance`,
`WantedExt.Biology.AdaptiveKalmanLearningRateWanted.averagedBelief`, and
`WantedExt.Biology.AdaptiveKalmanLearningRateWanted.encodingError` describe the averaged
stationary Kalman estimator and its scalar trade-off.

## Main results

`WantedExt.Biology.AdaptiveKalmanLearningRateWanted.adaptiveKalman_learningRate_tradeoff`
states the covariance limit, mean contraction, and learning-rate thresholds.

Source: H. Hsieh and M. M. Shanechi, "Optimizing the learning rate for adaptive estimation of
neural encoding models", PLoS Computational Biology 14 (2018), e1006168, Methods, equations
(1)–(10), Theorems 1–2, https://doi.org/10.1371/journal.pcbi.1006168. The source states
Theorems 1–2 for the original periodic filter within the approximation of its analysis; it does
not prove these exact statements about the averaged stationary model.
-/

@[expose] public section

namespace WantedExt.Biology.AdaptiveKalmanLearningRateWanted

open Matrix MeasureTheory ProbabilityTheory Filter Topology

/-- The stationary posterior variance `κ(h, s) = (√(h² s² + 4 h s) - h s) / (2 h)` in an
information eigenmode with information eigenvalue `h > 0` and learning rate `s > 0`. -/
noncomputable def kappa (h s : ℝ) : ℝ :=
  (Real.sqrt (h ^ 2 * s ^ 2 + 4 * h * s) - h * s) / (2 * h)

/-- The steady-state estimation-error variance `1 / √(h² + 4 h / s)` in an information eigenmode
with information eigenvalue `h > 0` and learning rate `s > 0`. -/
noncomputable def errorVariance (h s : ℝ) : ℝ :=
  1 / Real.sqrt (h ^ 2 + 4 * h / s)

/-- The mean-error contraction factor `κ(h, s) / (κ(h, s) + s)` in an information eigenmode, with
`κ = kappa`. -/
noncomputable def meanFactor (h s : ℝ) : ℝ :=
  kappa h s / (kappa h s + s)

/-- The observation matrix `B = diag(√h₁, …, √hₙ) Uᵀ` of the averaged model, used with unit
observation-noise covariance. -/
noncomputable def averagedObservation {n : ℕ} (U : Matrix (Fin n) (Fin n) ℝ)
    (h : Fin n → ℝ) : Matrix (Fin n) (Fin n) ℝ :=
  diagonal (fun i => Real.sqrt (h i)) * Uᵀ

/-- The posterior covariance `U diag(κ(h₁, s), …, κ(hₙ, s)) Uᵀ` of the averaged random-walk
estimator, with `κ = kappa`. -/
noncomputable def posteriorCovariance {n : ℕ} (U : Matrix (Fin n) (Fin n) ℝ)
    (h : Fin n → ℝ) (s : ℝ) : Matrix (Fin n) (Fin n) ℝ :=
  U * diagonal (fun i => kappa (h i) s) * Uᵀ

/-- The predicted steady-state error covariance `U diag(e(h₁, s), …, e(hₙ, s)) Uᵀ`, with
`e = errorVariance`, distinct from the posterior covariance. -/
noncomputable def steadyErrorCovariance {n : ℕ} (U : Matrix (Fin n) (Fin n) ℝ)
    (h : Fin n → ℝ) (s : ℝ) : Matrix (Fin n) (Fin n) ℝ :=
  U * diagonal (fun i => errorVariance (h i) s) * Uᵀ

/-- Kalman estimation in the averaged model: with observations `y_t = B ψ + z_t` for the fixed true
parameter `ψ`, `B = averagedObservation U h` and unit observation noise, the belief starts at mean
`μ₀` and covariance `U diag(κ(h₁, s), …, κ(hₙ, s)) Uᵀ`, and each step is one Kalman step with
identity dynamics, process covariance `s I`, observation matrix `B` and unit noise covariance. Only
the estimator uses the random-walk prior; the initial mean is arbitrary. -/
noncomputable def averagedBelief {n : ℕ} (U : Matrix (Fin n) (Fin n) ℝ)
    (h : Fin n → ℝ) (s : ℝ) (ψ μ₀ : EuclideanSpace ℝ (Fin n))
    (z : ℕ → EuclideanSpace ℝ (Fin n)) :
    ℕ → Cslib.MachineLearning.Sequence.KalmanFilter.Belief (Fin n)
  | 0 => ⟨μ₀, posteriorCovariance U h s⟩
  | t + 1 => Cslib.MachineLearning.Sequence.KalmanFilter.step 1 (s • 1)
      (averagedObservation U h) 1
      (toEuclideanLin (averagedObservation U h) ψ + z t)
      (averagedBelief U h s ψ μ₀ z t)

/-- The estimation error `g_t = ψ - m_t`, where `m_t` is the mean of the averaged belief at time
`t`, relative to the fixed true parameter `ψ` of the averaged encoding model. -/
noncomputable def encodingError {n : ℕ} (U : Matrix (Fin n) (Fin n) ℝ)
    (h : Fin n → ℝ) (s : ℝ) (ψ μ₀ : EuclideanSpace ℝ (Fin n))
    (z : ℕ → EuclideanSpace ℝ (Fin n)) (t : ℕ) : EuclideanSpace ℝ (Fin n) :=
  ψ - (averagedBelief U h s ψ μ₀ z t).mean

private theorem kappa_pos (h s : ℝ) (hh : 0 < h) (hs : 0 < s) : 0 < kappa h s := by
  unfold kappa
  apply div_pos _ (by positivity)
  apply sub_pos.mpr
  apply Real.lt_sqrt_of_sq_lt
  nlinarith [mul_pos hh hs]
private theorem kappa_equation (h s : ℝ) (hh : 0 < h) (hs : 0 < s) :
    h * kappa h s ^ 2 + h * s * kappa h s = s := by
  have hr := Real.sq_sqrt (show 0 ≤ h ^ 2 * s ^ 2 + 4 * h * s by positivity)
  have hroot : Real.sqrt (h ^ 2 * s ^ 2 + 4 * h * s) = 2 * h * kappa h s + h * s := by
    unfold kappa
    field_simp
    ring
  rw [hroot] at hr
  apply mul_left_cancel₀ (ne_of_gt hh)
  nlinarith
private theorem meanFactor_bounds (h s : ℝ) (hh : 0 < h) (hs : 0 < s) :
    0 < meanFactor h s ∧ meanFactor h s < 1 := by
  have hk := kappa_pos h s hh hs
  unfold meanFactor
  exact ⟨div_pos hk (by positivity), (div_lt_one (by positivity)).2 (by linarith)⟩
private theorem meanFactor_formula (h s : ℝ) (hh : 0 < h) (hs : 0 < s) :
    meanFactor h s = 1 - (Real.sqrt (h ^ 2 * s ^ 2 + 4 * h * s) - h * s) / 2 := by
  have hk := kappa_pos h s hh hs
  have he := kappa_equation h s hh hs
  have hks : kappa h s + s ≠ 0 := ne_of_gt (by positivity)
  have hr : (Real.sqrt (h ^ 2 * s ^ 2 + 4 * h * s) - h * s) / 2 = h * kappa h s := by
    unfold kappa
    field_simp
  rw [hr, meanFactor, div_eq_iff hks]
  nlinarith
private theorem meanFactor_equation (h s : ℝ) (hh : 0 < h) (hs : 0 < s) :
    h * s * meanFactor h s = (1 - meanFactor h s) ^ 2 := by
  have he := kappa_equation h s hh hs
  have hk := kappa_pos h s hh hs
  have hr : meanFactor h s = 1 - h * kappa h s := by
    rw [meanFactor_formula h s hh hs]
    unfold kappa
    field_simp
  rw [hr]
  nlinarith
private theorem errorVariance_strictMono (h : ℝ) (hh : 0 < h) :
    StrictMonoOn (errorVariance h) (Set.Ioi 0) := by
  intro a ha b hb hab
  have ha' : 0 < a := ha
  have hb' : 0 < b := hb
  have hi : 4 * h / b < 4 * h / a := (div_lt_div_iff₀ hb' ha').2 (by nlinarith)
  have hr : Real.sqrt (h ^ 2 + 4 * h / b) < Real.sqrt (h ^ 2 + 4 * h / a) :=
    Real.sqrt_lt_sqrt (by positivity) (by linarith)
  unfold errorVariance
  exact (one_div_lt_one_div (by positivity) (by positivity)).2 hr
private theorem meanFactor_strictAnti (h : ℝ) (hh : 0 < h) :
    StrictAntiOn (meanFactor h) (Set.Ioi 0) := by
  intro a ha b hb hab
  have ha' : 0 < a := ha
  have hb' : 0 < b := hb
  have hma := meanFactor_bounds h a hh ha'
  have hmb := meanFactor_bounds h b hh hb'
  have hea := meanFactor_equation h a hh ha'
  have heb := meanFactor_equation h b hh hb'
  have hid : h * (b - a) * meanFactor h a * meanFactor h b =
      (meanFactor h a - meanFactor h b) * (1 - meanFactor h a * meanFactor h b) := by
    nlinarith [congrArg (fun x => x * meanFactor h b) hea,
      congrArg (fun x => x * meanFactor h a) heb]
  have hba : 0 < b - a := sub_pos.mpr hab
  have hp : 0 < h * (b - a) * meanFactor h a * meanFactor h b :=
    mul_pos (mul_pos (mul_pos hh hba) hma.1) hmb.1
  have hprod : meanFactor h a * meanFactor h b < 1 := by
    nlinarith [mul_pos hma.1 (sub_pos.mpr hmb.2)]
  nlinarith
private theorem meanFactor_antitone_information (h₁ h₂ s : ℝ)
    (hh₁ : 0 < h₁) (hh₂ : 0 < h₂) (hs : 0 < s) (hle : h₁ ≤ h₂) :
    meanFactor h₂ s ≤ meanFactor h₁ s := by
  have hm₁ := meanFactor_bounds h₁ s hh₁ hs
  have hm₂ := meanFactor_bounds h₂ s hh₂ hs
  have he₁ := meanFactor_equation h₁ s hh₁ hs
  have he₂ := meanFactor_equation h₂ s hh₂ hs
  have hid : (h₂ - h₁) * s * meanFactor h₁ s * meanFactor h₂ s =
      (meanFactor h₁ s - meanFactor h₂ s) * (1 - meanFactor h₁ s * meanFactor h₂ s) := by
    nlinarith [congrArg (fun x => x * meanFactor h₂ s) he₁,
      congrArg (fun x => x * meanFactor h₁ s) he₂]
  have hp : 0 ≤ (h₂ - h₁) * s * meanFactor h₁ s * meanFactor h₂ s :=
    mul_nonneg (mul_nonneg (mul_nonneg (sub_nonneg.mpr hle) hs.le) hm₁.1.le) hm₂.1.le
  have hprod : meanFactor h₁ s * meanFactor h₂ s < 1 := by
    nlinarith [mul_pos hm₁.1 (sub_pos.mpr hm₂.2)]
  nlinarith

private theorem errorVariance_threshold (h V : ℝ) (hh : 0 < h) (hV : 0 < V)
    (hgap : h ^ 2 < (V⁻¹) ^ 2) :
    0 < 4 * h / ((V⁻¹) ^ 2 - h ^ 2) ∧ ∀ s : ℝ, 0 < s →
      (errorVariance h s ≤ V ↔ s ≤ 4 * h / ((V⁻¹) ^ 2 - h ^ 2)) := by
  have hd : 0 < (V⁻¹) ^ 2 - h ^ 2 := sub_pos.mpr hgap
  refine ⟨div_pos (by positivity) hd, fun s hs => ?_⟩
  have hr : 0 < Real.sqrt (h ^ 2 + 4 * h / s) := by positivity
  rw [errorVariance, one_div_le hr hV, Real.le_sqrt (by positivity) (by positivity)]
  rw [one_div, le_div_iff₀ hd]
  constructor
  · intro he
    have he' := (le_div_iff₀ hs).1 (show (V⁻¹) ^ 2 - h ^ 2 ≤ 4 * h / s by linarith)
    nlinarith
  · intro he
    have he' : (V⁻¹) ^ 2 - h ^ 2 ≤ 4 * h / s :=
      (le_div_iff₀ hs).2 (by nlinarith)
    linarith
private theorem meanFactor_at_threshold (h q : ℝ) (hh : 0 < h) (hq : 0 < q)
    (hq1 : q < 1) :
    0 < (1 - q) ^ 2 / (h * q) ∧
      meanFactor h ((1 - q) ^ 2 / (h * q)) = q := by
  have hs : 0 < (1 - q) ^ 2 / (h * q) := by positivity
  refine ⟨hs, ?_⟩
  have hm := meanFactor_bounds h ((1 - q) ^ 2 / (h * q)) hh hs
  have he := meanFactor_equation h ((1 - q) ^ 2 / (h * q)) hh hs
  have hqeq : h * ((1 - q) ^ 2 / (h * q)) * q = (1 - q) ^ 2 := by
    field_simp
  have hmul : (meanFactor h ((1 - q) ^ 2 / (h * q)) - q) *
      (meanFactor h ((1 - q) ^ 2 / (h * q)) + q - 2 -
        h * ((1 - q) ^ 2 / (h * q))) = 0 := by nlinarith
  rcases mul_eq_zero.mp hmul with heq | heq
  · exact sub_eq_zero.mp heq
  · have hp := mul_pos hh hs
    linarith
private theorem meanFactor_rate_threshold (h E C Δ : ℝ) (hh : 0 < h)
    (hE : 0 < E) (hE1 : E < 1) (hC : 0 < C) (hΔ : 0 < Δ) :
    let q := E ^ (Δ / C)
    let sE := (1 - q) ^ 2 / (h * q)
    0 < sE ∧ meanFactor h sE ^ (C / Δ) = E ∧ ∀ s : ℝ, 0 < s →
      (meanFactor h s ^ (C / Δ) ≤ E ↔ sE ≤ s) := by
  intro q sE
  have hq : 0 < q := Real.rpow_pos_of_pos hE _
  have hq1 : q < 1 := Real.rpow_lt_one hE.le hE1 (div_pos hΔ hC)
  have ht := meanFactor_at_threshold h q hh hq hq1
  have hqe : q ^ (C / Δ) = E := by
    dsimp [q]
    rw [← Real.rpow_mul hE.le]
    have hexp : Δ / C * (C / Δ) = 1 := by field_simp
    rw [hexp, Real.rpow_one]
  refine ⟨ht.1, by rw [ht.2, hqe], fun s hs => ?_⟩
  rw [← hqe, Real.rpow_le_rpow_iff (meanFactor_bounds h s hh hs).1.le hq.le
    (div_pos hC hΔ), ← ht.2]
  constructor
  · intro he
    by_contra hn
    have hlt := meanFactor_strictAnti h hh (show s ∈ Set.Ioi 0 from hs)
      (show sE ∈ Set.Ioi 0 from ht.1) (lt_of_not_ge hn)
    linarith
  · intro he
    rcases he.eq_or_lt with heq | hlt
    · change meanFactor h s ≤ meanFactor h sE
      rw [heq]
    · exact (meanFactor_strictAnti h hh (show sE ∈ Set.Ioi 0 from ht.1)
        (show s ∈ Set.Ioi 0 from hs) hlt).le

open scoped Matrix.Norms.L2Operator in
private theorem conjugatedDiagonal_norm (n : ℕ) [NeZero n]
    (U : Matrix (Fin n) (Fin n) ℝ) (hU : Uᵀ * U = 1) (d : Fin n → ℝ)
    (hd : ∀ i, 0 ≤ d i) (hmax : ∀ i, d i ≤ d 0) :
    ‖toEuclideanCLM (𝕜 := ℝ) (n := Fin n) (U * diagonal d * Uᵀ)‖ = d 0 := by
  have hu : U ∈ unitary (Matrix (Fin n) (Fin n) ℝ) :=
    Matrix.mem_unitaryGroup_iff'.2 (by simpa only [Matrix.star_eq_conjTranspose,
      Matrix.conjTranspose_eq_transpose_of_trivial] using hU)
  have hut : Uᵀ ∈ unitary (Matrix (Fin n) (Fin n) ℝ) :=
    Matrix.transpose_mem_unitaryGroup_iff.mpr hu
  rw [← Matrix.cstar_norm_def, CStarRing.norm_mul_mem_unitary _ hut,
    CStarRing.norm_mem_unitary_mul _ hu, Matrix.l2_opNorm_diagonal]
  apply le_antisymm
  · exact (pi_norm_le_iff_of_nonneg (hd 0)).2 fun i => by
      simpa only [Real.norm_eq_abs, abs_of_nonneg (hd i)] using hmax i
  · simpa only [Real.norm_eq_abs, abs_of_nonneg (hd 0)] using norm_le_pi_norm d 0
private theorem errorVariance_antitone_information (h₁ h₂ s : ℝ)
    (hh₁ : 0 < h₁) (hh₂ : 0 < h₂) (hs : 0 < s) (hle : h₁ ≤ h₂) :
    errorVariance h₂ s ≤ errorVariance h₁ s := by
  have hi : h₁ ^ 2 + 4 * h₁ / s ≤ h₂ ^ 2 + 4 * h₂ / s := by
    have := (div_le_div_iff_of_pos_right hs).2 (show 4 * h₁ ≤ 4 * h₂ by linarith)
    nlinarith
  unfold errorVariance
  exact one_div_le_one_div_of_le (by positivity) (Real.sqrt_le_sqrt hi)
private theorem kappa_gain (h s : ℝ) (hh : 0 < h) (hs : 0 < s) :
    (kappa h s + s) / (1 + h * (kappa h s + s)) = kappa h s := by
  have hk := kappa_pos h s hh hs
  have he := kappa_equation h s hh hs
  apply (div_eq_iff (ne_of_gt (show 0 < 1 + h * (kappa h s + s) by positivity))).2
  nlinarith
private theorem predicted_covariance (n : ℕ) (U : Matrix (Fin n) (Fin n) ℝ)
    (hU : Uᵀ * U = 1) (h : Fin n → ℝ) (s : ℝ) :
    posteriorCovariance U h s + s • 1 =
      U * diagonal (fun i => kappa (h i) s + s) * Uᵀ := by
  have huu : U ∈ Matrix.unitaryGroup (Fin n) ℝ :=
    Matrix.mem_unitaryGroup_iff'.2 (by simpa only [Matrix.star_eq_conjTranspose,
      Matrix.conjTranspose_eq_transpose_of_trivial] using hU)
  have hu : U * Uᵀ = 1 := by
    simpa only [Matrix.star_eq_conjTranspose, Matrix.conjTranspose_eq_transpose_of_trivial]
      using Matrix.mem_unitaryGroup_iff.1 huu
  rw [posteriorCovariance, ← Matrix.diagonal_add, Matrix.mul_add, Matrix.add_mul]
  congr 1
  simp [← Matrix.smul_one_eq_diagonal, hu]
private theorem innovation_covariance (n : ℕ) (U : Matrix (Fin n) (Fin n) ℝ)
    (hU : Uᵀ * U = 1) (h : Fin n → ℝ) (hpos : ∀ i, 0 < h i) (s : ℝ) :
    averagedObservation U h * (posteriorCovariance U h s + s • 1) *
        (averagedObservation U h)ᵀ + 1 =
      diagonal (fun i => 1 + h i * (kappa (h i) s + s)) := by
  rw [predicted_covariance n U hU h s]
  simp only [averagedObservation, Matrix.transpose_mul, Matrix.transpose_transpose,
    Matrix.diagonal_transpose]
  simp only [Matrix.mul_assoc, ← Matrix.mul_assoc Uᵀ U, hU, Matrix.one_mul]
  rw [← Matrix.mul_assoc, Matrix.diagonal_mul_diagonal, Matrix.diagonal_mul_diagonal]
  ext i j
  by_cases hij : i = j
  · subst j
    simp only [Matrix.add_apply, Matrix.diagonal_apply_eq, Matrix.one_apply_eq]
    have hr := Real.sq_sqrt (hpos i).le
    nlinarith [congrArg (fun x => x * (kappa (h i) s + s)) hr]
  · simp [hij]
private theorem stationary_gain (n : ℕ) (U : Matrix (Fin n) (Fin n) ℝ)
    (hU : Uᵀ * U = 1) (h : Fin n → ℝ) (hpos : ∀ i, 0 < h i)
    (s : ℝ) (hs : 0 < s) (m : EuclideanSpace ℝ (Fin n)) :
    Cslib.MachineLearning.Sequence.KalmanFilter.gain (averagedObservation U h) 1
      (Cslib.MachineLearning.Sequence.KalmanFilter.predict 1 (s • 1)
        ⟨m, posteriorCovariance U h s⟩) =
      U * diagonal (fun i => kappa (h i) s * Real.sqrt (h i)) := by
  simp only [Cslib.MachineLearning.Sequence.KalmanFilter.gain,
    Cslib.MachineLearning.Sequence.KalmanFilter.predict, Matrix.one_mul,
    Matrix.transpose_one, Matrix.mul_one]
  rw [innovation_covariance n U hU h hpos s, predicted_covariance n U hU h s]
  have hi : (diagonal (fun i => 1 + h i * (kappa (h i) s + s)))⁻¹ =
      diagonal (fun i => (1 + h i * (kappa (h i) s + s))⁻¹) := by
    apply Matrix.inv_eq_right_inv
    rw [Matrix.diagonal_mul_diagonal]
    ext i j
    by_cases hij : i = j
    · subst j
      simp only [Matrix.diagonal_apply_eq, Matrix.one_apply_eq]
      exact mul_inv_cancel₀ (ne_of_gt (show 0 < 1 + h i * (kappa (h i) s + s) by
        have hk := kappa_pos (h i) s (hpos i) hs
        exact add_pos zero_lt_one (mul_pos (hpos i) (add_pos hk hs))))
    · simp [hij]
  rw [hi]
  simp only [averagedObservation, Matrix.transpose_mul, Matrix.transpose_transpose,
    Matrix.diagonal_transpose]
  simp only [Matrix.mul_assoc, ← Matrix.mul_assoc Uᵀ U, hU, Matrix.one_mul]
  simp only [Matrix.diagonal_mul_diagonal]
  apply congrArg (fun d => U * diagonal d)
  funext i
  change (kappa (h i) s + s) * (Real.sqrt (h i) *
    (1 + h i * (kappa (h i) s + s))⁻¹) = kappa (h i) s * Real.sqrt (h i)
  have he := kappa_gain (h i) s (hpos i) hs
  rw [div_eq_mul_inv] at he
  calc _ = ((kappa (h i) s + s) * (1 + h i * (kappa (h i) s + s))⁻¹) *
      Real.sqrt (h i) := by ring
    _ = _ := by rw [he]

private theorem meanFactor_eq_one_sub (h s : ℝ) (hh : 0 < h) (hs : 0 < s) :
    meanFactor h s = 1 - h * kappa h s := by
  rw [meanFactor_formula h s hh hs]
  unfold kappa
  field_simp
private theorem stationary_residual (n : ℕ) (U : Matrix (Fin n) (Fin n) ℝ)
    (hU : Uᵀ * U = 1) (h : Fin n → ℝ) (hpos : ∀ i, 0 < h i)
    (s : ℝ) (hs : 0 < s) :
    1 - (U * diagonal (fun i => kappa (h i) s * Real.sqrt (h i))) *
        averagedObservation U h =
      U * diagonal (fun i => meanFactor (h i) s) * Uᵀ := by
  have huu : U ∈ Matrix.unitaryGroup (Fin n) ℝ :=
    Matrix.mem_unitaryGroup_iff'.2 (by simpa only [Matrix.star_eq_conjTranspose,
      Matrix.conjTranspose_eq_transpose_of_trivial] using hU)
  have hu : U * Uᵀ = 1 := by
    simpa only [Matrix.star_eq_conjTranspose, Matrix.conjTranspose_eq_transpose_of_trivial]
      using Matrix.mem_unitaryGroup_iff.1 huu
  have hd : diagonal (fun i => kappa (h i) s * Real.sqrt (h i) * Real.sqrt (h i)) +
      diagonal (fun i => meanFactor (h i) s) = (1 : Matrix (Fin n) (Fin n) ℝ) := by
    ext i j
    by_cases hij : i = j
    · subst j
      simp only [Matrix.add_apply, Matrix.diagonal_apply_eq, Matrix.one_apply_eq]
      rw [meanFactor_eq_one_sub (h i) s (hpos i) hs]
      nlinarith [congrArg (fun x => x * kappa (h i) s) (Real.sq_sqrt (hpos i).le)]
    · simp [hij]
  apply sub_eq_iff_eq_add.mpr
  rw [averagedObservation]
  simp only [Matrix.mul_assoc, ← Matrix.mul_assoc (diagonal _) (diagonal _),
    Matrix.diagonal_mul_diagonal]
  rw [← Matrix.mul_add, ← Matrix.add_mul, add_comm, hd, Matrix.one_mul, hu]
private theorem stationary_step_covariance (n : ℕ) (U : Matrix (Fin n) (Fin n) ℝ)
    (hU : Uᵀ * U = 1) (h : Fin n → ℝ) (hpos : ∀ i, 0 < h i)
    (s : ℝ) (hs : 0 < s) (m y : EuclideanSpace ℝ (Fin n)) :
    (Cslib.MachineLearning.Sequence.KalmanFilter.step 1 (s • 1)
      (averagedObservation U h) 1 y ⟨m, posteriorCovariance U h s⟩).cov =
      posteriorCovariance U h s := by
  simp only [Cslib.MachineLearning.Sequence.KalmanFilter.step,
    Cslib.MachineLearning.Sequence.KalmanFilter.update]
  rw [stationary_gain n U hU h hpos s hs m, stationary_residual n U hU h hpos s hs]
  simp only [Cslib.MachineLearning.Sequence.KalmanFilter.predict, Matrix.one_mul,
    Matrix.transpose_one, Matrix.mul_one]
  rw [predicted_covariance n U hU h s, posteriorCovariance]
  simp only [Matrix.mul_assoc, ← Matrix.mul_assoc Uᵀ U, hU, Matrix.one_mul]
  simp only [← Matrix.mul_assoc (diagonal _) (diagonal _), Matrix.diagonal_mul_diagonal]
  apply congrArg (fun d => U * (diagonal d * Uᵀ))
  funext i
  exact (div_mul_cancel₀ (kappa (h i) s)
    (ne_of_gt (show 0 < kappa (h i) s + s from add_pos (kappa_pos _ _ (hpos i) hs) hs)))
private theorem averagedBelief_covariance (n : ℕ) (U : Matrix (Fin n) (Fin n) ℝ)
    (hU : Uᵀ * U = 1) (h : Fin n → ℝ) (hpos : ∀ i, 0 < h i)
    (s : ℝ) (hs : 0 < s) (ψ μ₀ : EuclideanSpace ℝ (Fin n))
    (z : ℕ → EuclideanSpace ℝ (Fin n)) (t : ℕ) :
    (averagedBelief U h s ψ μ₀ z t).cov = posteriorCovariance U h s := by
  induction t with
  | zero => rfl
  | succ t ih =>
    rw [averagedBelief]
    have hb : averagedBelief U h s ψ μ₀ z t =
        ⟨(averagedBelief U h s ψ μ₀ z t).mean, posteriorCovariance U h s⟩ := by
      cases hb : averagedBelief U h s ψ μ₀ z t
      simp_all
    rw [hb]
    exact stationary_step_covariance n U hU h hpos s hs _ _

private theorem encodingError_step (n : ℕ) (U : Matrix (Fin n) (Fin n) ℝ)
    (hU : Uᵀ * U = 1) (h : Fin n → ℝ) (hpos : ∀ i, 0 < h i)
    (s : ℝ) (hs : 0 < s) (ψ μ₀ : EuclideanSpace ℝ (Fin n))
    (z : ℕ → EuclideanSpace ℝ (Fin n)) (t : ℕ) :
    encodingError U h s ψ μ₀ z (t + 1) =
      toEuclideanLin (U * diagonal (fun i => meanFactor (h i) s) * Uᵀ)
        (encodingError U h s ψ μ₀ z t) -
      toEuclideanLin (U * diagonal (fun i => kappa (h i) s * Real.sqrt (h i))) (z t) := by
  have hb : averagedBelief U h s ψ μ₀ z t =
      ⟨(averagedBelief U h s ψ μ₀ z t).mean, posteriorCovariance U h s⟩ := by
    have hcov := averagedBelief_covariance n U hU h hpos s hs ψ μ₀ z t
    cases hb : averagedBelief U h s ψ μ₀ z t
    simp_all
  conv_lhs => rw [encodingError, averagedBelief, hb]
  simp only [Cslib.MachineLearning.Sequence.KalmanFilter.step,
    Cslib.MachineLearning.Sequence.KalmanFilter.update]
  rw [stationary_gain n U hU h hpos s hs]
  simp only [Cslib.MachineLearning.Sequence.KalmanFilter.predict]
  have hA : toEuclideanCLM (𝕜 := ℝ) (n := Fin n)
        (U * diagonal (fun i => meanFactor (h i) s) * Uᵀ) =
      1 - toEuclideanCLM (𝕜 := ℝ) (n := Fin n)
        (U * diagonal (fun i => kappa (h i) s * Real.sqrt (h i))) *
      toEuclideanCLM (𝕜 := ℝ) (n := Fin n) (averagedObservation U h) := by
    rw [← map_mul, ← map_one (toEuclideanCLM (𝕜 := ℝ) (n := Fin n)), ← map_sub,
      stationary_residual n U hU h hpos s hs]
  change ψ - ((toEuclideanCLM (𝕜 := ℝ) 1) _ +
      (toEuclideanCLM (𝕜 := ℝ) _) ((toEuclideanCLM (𝕜 := ℝ) _) ψ + z t -
        (toEuclideanCLM (𝕜 := ℝ) _) ((toEuclideanCLM (𝕜 := ℝ) 1) _))) =
    (toEuclideanCLM (𝕜 := ℝ) _) (ψ - (averagedBelief U h s ψ μ₀ z t).mean) -
      (toEuclideanCLM (𝕜 := ℝ) _) (z t)
  rw [hA]
  simp only [map_one, one_apply_eq_self, sub_apply,
    mul_apply_eq_comp, map_sub, map_add]
  abel
private theorem encodingError_integrable (n : ℕ) (U : Matrix (Fin n) (Fin n) ℝ)
    (hU : Uᵀ * U = 1) (h : Fin n → ℝ) (hpos : ∀ i, 0 < h i)
    (s : ℝ) (hs : 0 < s) (ψ μ₀ : EuclideanSpace ℝ (Fin n))
    (Ω : Type*) [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
    (z : ℕ → Ω → EuclideanSpace ℝ (Fin n)) (hz : ∀ t, Measurable (z t))
    (hlaw : ∀ t, P.map (z t) = multivariateGaussian 0 1) (t : ℕ) :
    Integrable (fun ω => encodingError U h s ψ μ₀ (fun k => z k ω) t) P := by
  have hi (k : ℕ) : Integrable (z k) P := by
    apply HasGaussianLaw.integrable
    refine ⟨(hz k).aemeasurable, ?_⟩
    rw [hlaw k]
    infer_instance
  induction t with
  | zero =>
    change Integrable (fun _ : Ω => ψ - μ₀) P
    exact integrable_const _
  | succ t ih =>
    simp_rw [encodingError_step n U hU h hpos s hs]
    exact ((toEuclideanCLM (𝕜 := ℝ) (n := Fin n) _).integrable_comp ih).sub
      ((toEuclideanCLM (𝕜 := ℝ) (n := Fin n) _).integrable_comp (hi t))
private theorem encodingError_mean_step (n : ℕ) (U : Matrix (Fin n) (Fin n) ℝ)
    (hU : Uᵀ * U = 1) (h : Fin n → ℝ) (hpos : ∀ i, 0 < h i)
    (s : ℝ) (hs : 0 < s) (ψ μ₀ : EuclideanSpace ℝ (Fin n))
    (Ω : Type*) [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
    (z : ℕ → Ω → EuclideanSpace ℝ (Fin n)) (hz : ∀ t, Measurable (z t))
    (hlaw : ∀ t, P.map (z t) = multivariateGaussian 0 1) (t : ℕ) :
    (∫ ω, encodingError U h s ψ μ₀ (fun k => z k ω) (t + 1) ∂P) =
      toEuclideanLin (U * diagonal (fun i => meanFactor (h i) s) * Uᵀ)
        (∫ ω, encodingError U h s ψ μ₀ (fun k => z k ω) t ∂P) := by
  have hg := encodingError_integrable n U hU h hpos s hs ψ μ₀ Ω P z hz hlaw t
  have hgz : HasGaussianLaw (z t) P := by
    refine ⟨(hz t).aemeasurable, ?_⟩
    rw [hlaw t]
    infer_instance
  have hi : (∫ ω, z t ω ∂P) = 0 := by
    change (∫ ω, id (z t ω) ∂P) = 0
    rw [← integral_map (hz t).aemeasurable
      (show AEStronglyMeasurable id (P.map (z t)) from by fun_prop), hlaw t]
    change (∫ x : EuclideanSpace ℝ (Fin n), x ∂multivariateGaussian 0 1) = 0
    exact integral_id_multivariateGaussian
  simp_rw [encodingError_step n U hU h hpos s hs]
  change (∫ ω, (toEuclideanCLM (𝕜 := ℝ) (n := Fin n) _)
      (encodingError U h s ψ μ₀ (fun k => z k ω) t) -
      (toEuclideanCLM (𝕜 := ℝ) (n := Fin n) _) (z t ω) ∂P) =
    (toEuclideanCLM (𝕜 := ℝ) (n := Fin n) _) _
  rw [integral_sub ((toEuclideanCLM (𝕜 := ℝ) (n := Fin n) _).integrable_comp hg)
    ((toEuclideanCLM (𝕜 := ℝ) (n := Fin n) _).integrable_comp hgz.integrable)]
  rw [ContinuousLinearMap.integral_comp_comm _ hg,
    ContinuousLinearMap.integral_comp_comm _ hgz.integrable, hi, map_zero, sub_zero]

private theorem meanError_bound (n : ℕ) [NeZero n] (U : Matrix (Fin n) (Fin n) ℝ)
    (hU : Uᵀ * U = 1) (h : Fin n → ℝ) (hpos : ∀ i, 0 < h i) (horder : Monotone h)
    (s : ℝ) (hs : 0 < s) (ψ μ₀ : EuclideanSpace ℝ (Fin n))
    (Ω : Type*) [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
    (z : ℕ → Ω → EuclideanSpace ℝ (Fin n)) (hz : ∀ t, Measurable (z t))
    (hlaw : ∀ t, P.map (z t) = multivariateGaussian 0 1) (t : ℕ) :
    ‖∫ ω, encodingError U h s ψ μ₀ (fun k => z k ω) t ∂P‖ ≤
      meanFactor (h 0) s ^ t * ‖ψ - μ₀‖ := by
  have hn := conjugatedDiagonal_norm n U hU (fun i => meanFactor (h i) s)
    (fun i => (meanFactor_bounds (h i) s (hpos i) hs).1.le)
    (fun i => meanFactor_antitone_information (h 0) (h i) s (hpos 0) (hpos i) hs
      (horder (Fin.zero_le i)))
  induction t with
  | zero => simp [encodingError, averagedBelief]
  | succ t ih =>
    rw [encodingError_mean_step n U hU h hpos s hs ψ μ₀ Ω P z hz hlaw t]
    change ‖(toEuclideanCLM (𝕜 := ℝ) (n := Fin n) _) _‖ ≤ _
    calc _ ≤ ‖toEuclideanCLM (𝕜 := ℝ) (n := Fin n)
          (U * diagonal (fun i => meanFactor (h i) s) * Uᵀ)‖ *
          ‖∫ ω, encodingError U h s ψ μ₀ (fun k => z k ω) t ∂P‖ :=
        ContinuousLinearMap.le_opNorm _ _
      _ ≤ meanFactor (h 0) s * (meanFactor (h 0) s ^ t * ‖ψ - μ₀‖) := by
        rw [hn]
        exact mul_le_mul_of_nonneg_left ih (meanFactor_bounds _ _ (hpos 0) hs).1.le
      _ = _ := by rw [pow_succ]; ring

private theorem errorVariance_identity (h s : ℝ) (hh : 0 < h) (hs : 0 < s) :
    errorVariance h s * (1 - meanFactor h s ^ 2) = h * kappa h s ^ 2 := by
  have hk := kappa_pos h s hh hs
  have hm := meanFactor_bounds h s hh hs
  have he := kappa_equation h s hh hs
  have ha := meanFactor_eq_one_sub h s hh hs
  have harg : 0 ≤ h ^ 2 + 4 * h / s := by positivity
  have hr := Real.sq_sqrt harg
  have hrpos : 0 < Real.sqrt (h ^ 2 + 4 * h / s) := by positivity
  have hrel : (h ^ 2 + 4 * h / s) * kappa h s ^ 2 =
      (1 + meanFactor h s) ^ 2 := by
    rw [ha]
    apply (mul_left_cancel₀ (ne_of_gt hs))
    field_simp
    nlinarith
  have hroot : Real.sqrt (h ^ 2 + 4 * h / s) * kappa h s = 1 + meanFactor h s := by
    have hsq := congrArg (fun x => x * kappa h s ^ 2) hr
    have hp := mul_pos hrpos hk
    nlinarith
  unfold errorVariance
  rw [div_mul_eq_mul_div, one_mul]
  apply (div_eq_iff (ne_of_gt hrpos)).2
  nlinarith [congrArg (fun x => x * h * kappa h s) hroot]

private theorem encodingError_congr (n : ℕ) (U : Matrix (Fin n) (Fin n) ℝ)
    (hU : Uᵀ * U = 1) (h : Fin n → ℝ) (hpos : ∀ i, 0 < h i)
    (s : ℝ) (hs : 0 < s) (ψ μ₀ : EuclideanSpace ℝ (Fin n))
    (z z' : ℕ → EuclideanSpace ℝ (Fin n)) (t : ℕ) (heq : ∀ k < t, z k = z' k) :
    encodingError U h s ψ μ₀ z t = encodingError U h s ψ μ₀ z' t := by
  induction t with
  | zero => rfl
  | succ t ih =>
    rw [encodingError_step n U hU h hpos s hs, encodingError_step n U hU h hpos s hs,
      ih (fun k hk => heq k (Nat.lt_succ_of_lt hk)), heq t (Nat.lt_succ_self t)]
private theorem encodingError_measurable (n : ℕ) (U : Matrix (Fin n) (Fin n) ℝ)
    (hU : Uᵀ * U = 1) (h : Fin n → ℝ) (hpos : ∀ i, 0 < h i)
    (s : ℝ) (hs : 0 < s) (ψ μ₀ : EuclideanSpace ℝ (Fin n))
    (Ω : Type*) [MeasurableSpace Ω] (z : ℕ → Ω → EuclideanSpace ℝ (Fin n))
    (hz : ∀ k, Measurable (z k)) (t : ℕ) :
    Measurable (fun ω => encodingError U h s ψ μ₀ (fun k => z k ω) t) := by
  induction t with
  | zero =>
    change Measurable (fun _ : Ω => ψ - μ₀)
    exact measurable_const
  | succ t ih =>
    simp_rw [encodingError_step n U hU h hpos s hs]
    exact ((MetaMathlibExt.continuous_toEuclideanLin _).measurable.comp ih).sub
      ((MetaMathlibExt.continuous_toEuclideanLin _).measurable.comp (hz t))
private theorem encodingError_indep (n : ℕ) (U : Matrix (Fin n) (Fin n) ℝ)
    (hU : Uᵀ * U = 1) (h : Fin n → ℝ) (hpos : ∀ i, 0 < h i)
    (s : ℝ) (hs : 0 < s) (ψ μ₀ : EuclideanSpace ℝ (Fin n))
    (Ω : Type*) [MeasurableSpace Ω] (P : Measure Ω)
    (z : ℕ → Ω → EuclideanSpace ℝ (Fin n)) (hz : ∀ k, Measurable (z k))
    (hind : iIndepFun z P) (t : ℕ) :
    IndepFun (fun ω => encodingError U h s ψ μ₀ (fun k => z k ω) t) (z t) P := by
  classical
  let f := fun ζ : (Finset.range t) → EuclideanSpace ℝ (Fin n) =>
    encodingError U h s ψ μ₀ (fun k => if hk : k ∈ Finset.range t then ζ ⟨k, hk⟩ else 0) t
  have hf : Measurable f := by
    apply encodingError_measurable n U hU h hpos s hs ψ μ₀
    intro k
    split_ifs <;> fun_prop
  have hd : Disjoint (Finset.range t) {t} := by simp
  have hi := (iIndepFun.indepFun_finset (Finset.range t) {t} hd hind hz).comp hf
    (show Measurable (fun ζ : ({t} : Finset ℕ) → EuclideanSpace ℝ (Fin n) =>
      ζ ⟨t, Finset.mem_singleton_self t⟩) from by fun_prop)
  have heq : (f ∘ (fun ω (i : Finset.range t) => z i ω)) =
      (fun ω => encodingError U h s ψ μ₀ (fun k => z k ω) t) := by
    funext ω
    apply encodingError_congr n U hU h hpos s hs
    intro k hk
    simp [Finset.mem_range.mpr hk]
  rw [heq] at hi
  exact hi

private theorem encodingError_covariance (n : ℕ) (U : Matrix (Fin n) (Fin n) ℝ)
    (hU : Uᵀ * U = 1) (h : Fin n → ℝ) (hpos : ∀ i, 0 < h i)
    (s : ℝ) (hs : 0 < s) (ψ μ₀ : EuclideanSpace ℝ (Fin n))
    (Ω : Type*) [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
    (z : ℕ → Ω → EuclideanSpace ℝ (Fin n)) (hz : ∀ k, Measurable (z k))
    (hind : iIndepFun z P) (hlaw : ∀ k, P.map (z k) = multivariateGaussian 0 1) (t : ℕ) :
    (fun i j => covariance
      (fun ω => encodingError U h s ψ μ₀ (fun k => z k ω) t i)
      (fun ω => encodingError U h s ψ μ₀ (fun k => z k ω) t j) P :
        Matrix (Fin n) (Fin n) ℝ) =
      U * diagonal (fun i => errorVariance (h i) s *
        (1 - meanFactor (h i) s ^ (2 * t))) * Uᵀ := by
  let A := U * diagonal (fun i => meanFactor (h i) s) * Uᵀ
  let K := U * diagonal (fun i => kappa (h i) s * Real.sqrt (h i))
  let C := fun t : ℕ => U * diagonal (fun i => errorVariance (h i) s *
    (1 - meanFactor (h i) s ^ (2 * t))) * Uᵀ
  let g := fun t ω => encodingError U h s ψ μ₀ (fun k => z k ω) t
  have hC (t : ℕ) : (C t).PosSemidef := by
    have hd : (diagonal (fun i => errorVariance (h i) s *
        (1 - meanFactor (h i) s ^ (2 * t)))).PosSemidef :=
      Matrix.posSemidef_diagonal_iff.mpr fun i => mul_nonneg
        (by unfold errorVariance; positivity)
        (sub_nonneg.mpr (pow_le_one₀ (meanFactor_bounds _ _ (hpos i) hs).1.le
          (meanFactor_bounds _ _ (hpos i) hs).2.le))
    simpa only [Matrix.conjTranspose_eq_transpose_of_trivial] using
      hd.mul_mul_conjTranspose_same U
  have hQ : ((-K) * 1 * (-K)ᵀ).PosSemidef := by
    simpa only [Matrix.conjTranspose_eq_transpose_of_trivial] using
      (Matrix.PosSemidef.one : (1 : Matrix (Fin n) (Fin n) ℝ).PosSemidef).mul_mul_conjTranspose_same
        (-K)
  have hrec (t : ℕ) : A * C t * Aᵀ + (-K) * 1 * (-K)ᵀ = C (t + 1) := by
    simp only [A, C, K, Matrix.transpose_mul, Matrix.transpose_transpose,
      Matrix.diagonal_transpose, Matrix.transpose_neg, Matrix.mul_one, Matrix.neg_mul,
      Matrix.mul_neg, neg_neg, Matrix.mul_assoc, ← Matrix.mul_assoc Uᵀ U, hU,
      Matrix.one_mul]
    simp only [← Matrix.mul_assoc (diagonal _) (diagonal _), Matrix.diagonal_mul_diagonal]
    rw [← Matrix.mul_add, ← Matrix.add_mul, Matrix.diagonal_add]
    apply congrArg (fun d => U * (diagonal d * Uᵀ))
    funext i
    have hi := errorVariance_identity (h i) s (hpos i) hs
    have hr := Real.sq_sqrt (hpos i).le
    rw [Nat.mul_add, pow_add, pow_mul, pow_two]
    nlinarith [congrArg (fun x => x * kappa (h i) s ^ 2) hr]
  have hm (t : ℕ) : P.map (g t) =
      multivariateGaussian (toEuclideanLin (A ^ t) (ψ - μ₀)) (C t) := by
    induction t with
    | zero =>
      simp [g, encodingError, averagedBelief, C,
        multivariateGaussian]
    | succ t ih =>
      have hw' : P.map (fun ω => toEuclideanLin (-K) (z t ω)) =
          multivariateGaussian 0 ((-K) * 1 * (-K)ᵀ) := by
        change P.map ((toEuclideanLin (-K)) ∘ (z t)) = _
        rw [← Measure.map_map (MetaMathlibExt.continuous_toEuclideanLin _).measurable (hz t),
          hlaw t, MetaMathlibExt.map_toEuclideanLin_multivariateGaussian _ _ Matrix.PosSemidef.one,
          map_zero]
      have hind' := (encodingError_indep n U hU h hpos s hs ψ μ₀ Ω P z hz hind t).comp
        measurable_id (MetaMathlibExt.continuous_toEuclideanLin (-K)).measurable
      have hr := MetaMathlibExt.map_linear_add_of_indepFun
        (encodingError_measurable n U hU h hpos s hs ψ μ₀ Ω z hz t)
        ((MetaMathlibExt.continuous_toEuclideanLin _).measurable.comp (hz t))
        hind' (hC t) hQ ih hw' A
      have heq : (fun ω => toEuclideanLin A (g t ω) + toEuclideanLin (-K) (z t ω)) =
          g (t + 1) := by
        funext ω
        dsimp only [g]
        rw [encodingError_step n U hU h hpos s hs]
        change (toEuclideanCLM (𝕜 := ℝ) A) _ + (toEuclideanCLM (𝕜 := ℝ) (-K)) _ =
          (toEuclideanCLM (𝕜 := ℝ) A) _ - (toEuclideanCLM (𝕜 := ℝ) K) _
        simp only [map_neg, neg_apply, sub_eq_add_neg]
      change P.map (fun ω => toEuclideanLin A (g t ω) + toEuclideanLin (-K) (z t ω)) = _ at hr
      rw [heq, hrec, add_zero] at hr
      have hmean : toEuclideanLin A (toEuclideanLin (A ^ t) (ψ - μ₀)) =
          toEuclideanLin (A ^ (t + 1)) (ψ - μ₀) := by
        change (toEuclideanCLM (𝕜 := ℝ) A) ((toEuclideanCLM (𝕜 := ℝ) (A ^ t)) _) =
          (toEuclideanCLM (𝕜 := ℝ) (A ^ (t + 1))) _
        simp only [pow_succ', map_mul, mul_apply_eq_comp]
      rwa [hmean] at hr
  ext i j
  have hg := encodingError_measurable n U hU h hpos s hs ψ μ₀ Ω z hz t
  have he := covariance_map
    (show AEStronglyMeasurable (fun x : EuclideanSpace ℝ (Fin n) => x i) (P.map (g t)) by fun_prop)
    (show AEStronglyMeasurable (fun x : EuclideanSpace ℝ (Fin n) => x j) (P.map (g t)) by fun_prop)
    hg.aemeasurable
  rw [hm, covariance_eval_multivariateGaussian (hC t)] at he
  exact he.symm

/-- Learning-rate trade-off for adaptive estimation of a fixed linear neural encoding parameter.
The scalar model is `y_t = ψᵀ v_t + z_t`, with independent Gaussian noise of variance `Z > 0`.
For periodic regressors, the analysis replaces their time-varying information matrices by the
period average `H`. Here that approximation is specified as the equivalent observation model
`y_t = B ψ + z_t`, where `B = diagonal (sqrt ∘ h) * Uᵀ`, `Bᵀ B = H`, and `z_t` are independent
standard Gaussian vectors. The estimator uses identity dynamics and process covariance `s I`.
Its posterior covariance is initialized at the stationary solution; the initial mean is arbitrary.
Thus the exact expectations below concern this averaged stationary estimator. They do not assert
exact constant-coefficient dynamics for the original periodic filter.

The actual error covariance tends to `U diag(1 / sqrt(h_i² + 4 h_i / s)) Uᵀ`, whose eigenvalues
strictly increase with the positive learning rate. Mean errors contract with factors
`κ_i / (κ_i + s) = 1 - (sqrt(h_i² s² + 4 h_i s) - h_i s) / 2`, strictly decreasing in `s`.
Here `U` is orthogonal, every `hᵢ > 0`, and `h` is increasing, so `h₀` is the smallest
information eigenvalue; it gives the largest factor, and its factor is the Euclidean norm of the
mean-error map.
For `V > 0` and `V⁻² > h₀²`, the largest rate satisfying the error-covariance spectral-norm bound
is `4 h₀ / (V⁻² - h₀²)`. For `0 < E < 1`, `C > 0` and `Δ > 0`, the smallest rate with
`meanFactor h₀ s ^ (C / Δ) ≤ E` is `(1 - q)² / (h₀ q)`, where `q = E ^ (Δ / C)`.
Real powers express the analysis's interpolated sampling horizon; at integer `C / Δ` this is
also an upper bound on the relative mean error. Dimension and period are positive.

Source: H. Hsieh and M. M. Shanechi, "Optimizing the learning rate for adaptive estimation of
neural encoding models", PLoS Computational Biology 14 (2018), e1006168, Methods, equations
(1)–(10), Theorems 1–2, https://doi.org/10.1371/journal.pcbi.1006168. The source states
Theorems 1–2 for the original periodic filter within the approximation of its analysis; it does
not prove these exact statements about the averaged stationary model. -/
public theorem adaptiveKalman_learningRate_tradeoff
    (n : ℕ) [NeZero n] (T : ℕ) (hT : 0 < T) (Z : ℝ) (hZ : 0 < Z)
    (v : ℕ → Fin n → ℝ) (hv : Function.Periodic v T)
    (U : Matrix (Fin n) (Fin n) ℝ) (hU : Uᵀ * U = 1)
    (h : Fin n → ℝ) (hpos : ∀ i, 0 < h i) (horder : Monotone h)
    (haverage : (T : ℝ)⁻¹ • (∑ t ∈ Finset.range T,
      (Z⁻¹ • vecMulVec (v (t + 1)) (v (t + 1)))) = U * diagonal h * Uᵀ)
    (Ω : Type*) [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
    (z : ℕ → Ω → EuclideanSpace ℝ (Fin n)) (hz : ∀ t, Measurable (z t))
    (hind : iIndepFun z P) (hlaw : ∀ t, P.map (z t) = multivariateGaussian 0 1)
    (ψ μ₀ : EuclideanSpace ℝ (Fin n)) :
    ∀ s : ℝ, 0 < s →
      let g := fun t ω => encodingError U h s ψ μ₀ (fun k => z k ω) t
      let A := U * diagonal (fun i => meanFactor (h i) s) * Uᵀ
      (Tendsto (fun t => (fun i j => covariance (fun ω => g t ω i)
        (fun ω => g t ω j) P : Matrix (Fin n) (Fin n) ℝ))
        atTop (𝓝 (steadyErrorCovariance U h s))) ∧
      (∀ i, StrictMonoOn (errorVariance (h i)) (Set.Ioi 0)) ∧
      (∀ t, (∫ ω, g (t + 1) ω ∂P) = toEuclideanLin A (∫ ω, g t ω ∂P)) ∧
      (∀ i, meanFactor (h i) s =
        1 - (Real.sqrt ((h i) ^ 2 * s ^ 2 + 4 * h i * s) - h i * s) / 2) ∧
      (∀ i, 0 < meanFactor (h i) s ∧ meanFactor (h i) s < 1) ∧
      (∀ i, StrictAntiOn (meanFactor (h i)) (Set.Ioi 0)) ∧
      (∀ i, meanFactor (h i) s ≤ meanFactor (h 0) s) ∧
      ‖toEuclideanCLM (𝕜 := ℝ) (n := Fin n) A‖ = meanFactor (h 0) s ∧
      (∀ t, ‖∫ ω, g t ω ∂P‖ ≤ meanFactor (h 0) s ^ t * ‖ψ - μ₀‖) ∧
      (∀ V : ℝ, 0 < V → (V⁻¹) ^ 2 > (h 0) ^ 2 →
        let sV := 4 * h 0 / ((V⁻¹) ^ 2 - (h 0) ^ 2)
        0 < sV ∧ ∀ s' : ℝ, 0 < s' →
          (‖toEuclideanCLM (𝕜 := ℝ) (n := Fin n) (steadyErrorCovariance U h s')‖ ≤ V ↔ s' ≤ sV)) ∧
      (∀ E C Δ : ℝ, 0 < E → E < 1 → 0 < C → 0 < Δ →
        let q := E ^ (Δ / C)
        let sE := (1 - q) ^ 2 / (h 0 * q)
        0 < sE ∧ meanFactor (h 0) sE ^ (C / Δ) = E ∧
          ∀ s' : ℝ, 0 < s' →
            (meanFactor (h 0) s' ^ (C / Δ) ≤ E ↔ sE ≤ s'))
    := by
  have _ := hT
  have _ := hZ
  have _ := hv
  have _ := haverage
  intro s hs g A
  have hmax (i : Fin n) : meanFactor (h i) s ≤ meanFactor (h 0) s :=
    meanFactor_antitone_information (h 0) (h i) s (hpos 0) (hpos i) hs
      (horder (Fin.zero_le i))
  refine ⟨?_, fun i => errorVariance_strictMono (h i) (hpos i),
    fun t => encodingError_mean_step n U hU h hpos s hs ψ μ₀ Ω P z hz hlaw t,
    fun i => meanFactor_formula (h i) s (hpos i) hs,
    fun i => meanFactor_bounds (h i) s (hpos i) hs,
    fun i => meanFactor_strictAnti (h i) (hpos i), hmax,
    conjugatedDiagonal_norm n U hU _ (fun i => (meanFactor_bounds _ _ (hpos i) hs).1.le) hmax,
    meanError_bound n U hU h hpos horder s hs ψ μ₀ Ω P z hz hlaw,
    ?_, fun E C Δ hE hE1 hC hΔ =>
      meanFactor_rate_threshold (h 0) E C Δ (hpos 0) hE hE1 hC hΔ⟩
  · have ht : Tendsto (fun t => fun i : Fin n => errorVariance (h i) s *
        (1 - meanFactor (h i) s ^ (2 * t))) atTop
        (𝓝 (fun i => errorVariance (h i) s)) := by
      apply tendsto_pi_nhds.2
      intro i
      have hb := meanFactor_bounds (h i) s (hpos i) hs
      have hp := tendsto_pow_atTop_nhds_zero_of_lt_one
        (sq_nonneg (meanFactor (h i) s)) (show meanFactor (h i) s ^ 2 < 1 by nlinarith)
      simpa only [← pow_mul, mul_zero, sub_zero, mul_one] using
        (tendsto_const_nhds.mul (tendsto_const_nhds.sub hp) :
          Tendsto (fun t => errorVariance (h i) s * (1 - (meanFactor (h i) s ^ 2) ^ t))
            atTop (𝓝 (errorVariance (h i) s * (1 - 0))))
    have hcont : Continuous (fun d : Fin n → ℝ => diagonal d) := by fun_prop
    have htd := hcont.tendsto (fun i => errorVariance (h i) s)
    have hlim : Tendsto (fun t => U * diagonal (fun i => errorVariance (h i) s *
        (1 - meanFactor (h i) s ^ (2 * t))) * Uᵀ) atTop
        (𝓝 (U * diagonal (fun i => errorVariance (h i) s) * Uᵀ)) :=
      (tendsto_const_nhds.mul (htd.comp ht)).mul tendsto_const_nhds
    have heq : (fun t => (fun i j => covariance (fun ω => g t ω i)
        (fun ω => g t ω j) P : Matrix (Fin n) (Fin n) ℝ)) =
        (fun t => U * diagonal (fun i => errorVariance (h i) s *
          (1 - meanFactor (h i) s ^ (2 * t))) * Uᵀ) := by
      funext t
      exact encodingError_covariance n U hU h hpos s hs ψ μ₀ Ω P z hz hind hlaw t
    change Tendsto (fun t => (fun i j => covariance (fun ω => g t ω i)
      (fun ω => g t ω j) P : Matrix (Fin n) (Fin n) ℝ)) atTop
      (𝓝 (steadyErrorCovariance U h s))
    rw [heq]
    exact hlim
  · intro V hV hgap sV
    have ht := errorVariance_threshold (h 0) V (hpos 0) hV hgap
    refine ⟨ht.1, fun s' hs' => ?_⟩
    have hn := conjugatedDiagonal_norm n U hU (fun i => errorVariance (h i) s')
      (fun i => by unfold errorVariance; positivity)
      (fun i => errorVariance_antitone_information (h 0) (h i) s' (hpos 0) (hpos i) hs'
        (horder (Fin.zero_le i)))
    rw [steadyErrorCovariance, hn]
    exact ht.2 s' hs'


end WantedExt.Biology.AdaptiveKalmanLearningRateWanted
