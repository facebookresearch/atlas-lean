/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import MathlibExt.Probability.Distributions.GaussianMeanError
import CSLibExt.MachineLearning.Bayesian.NormalNormal
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import MathlibExt.Probability.Distributions.GaussianCdf
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

/-! # Aggregation of Gaussian step-selection densities

Locations range over the real line. Variance is the square of the step standard deviation.
The affine case concerns signed densities on the full line: restriction and renormalization on
a half-line is a different model. For positive constant multiples of exponential weights, the
normalized transitions are probability densities.
-/

@[expose] public section

open MeasureTheory ProbabilityTheory Cslib.MachineLearning.Bayesian Filter
open scoped NNReal Topology

namespace StepSelection

/-- Gaussian habitat normalizer: the expectation of the weight `w` at a Gaussian destination
with starting point `y` and variance `v`. At zero variance this is `w y`; for a weight not
integrable against this law the Bochner integral is zero.

Sources: Schlägel and Lewis, *Robustness of movement models*, equation (14).
https://doi.org/10.1007/s00285-016-1005-5. -/
noncomputable def normalizer (w : ℝ → ℝ) (v : ℝ≥0) (y : ℝ) : ℝ :=
  ∫ z, w z ∂gaussianReal y v

/-- The real-line step-selection density with variance `v` is the Gaussian density times the
weight at the destination `x` divided by the Gaussian mean of the weight starting at `y`.
Real division returns zero for a zero normalizer. The formula need not be nonnegative for
signed weights; nonzero variance and a positive integrable weight give a probability density.

Sources: Schlägel and Lewis, *Robustness of movement models*, equation (14).
https://doi.org/10.1007/s00285-016-1005-5. -/
noncomputable def step (w : ℝ → ℝ) (v : ℝ≥0) (y x : ℝ) : ℝ :=
  gaussianPDFReal y v x * w x / normalizer w v y

/-- The density of `k + 1` successive transitions with density `p`: zero *additional* steps
means `p` itself, and each further step integrates over the previous location on the real line.
A nonintegrable real integrand has integral zero by the Bochner convention.

Sources: Schlägel and Lewis, *Robustness of movement models*, equation (26).
https://doi.org/10.1007/s00285-016-1005-5. -/
noncomputable def successive (p : ℝ → ℝ → ℝ) : ℕ → ℝ → ℝ → ℝ
  | 0 => p
  | k + 1 => fun y x => ∫ z, p z x * successive p k y z

private theorem integral_transition {u v : ℝ≥0} (hu : u ≠ 0) (hv : v ≠ 0) (x y : ℝ) :
    ∫ z, gaussianPDFReal z v x * gaussianPDFReal y u z = gaussianPDFReal y (u + v) x := by
  simp_rw [mul_comm (gaussianPDFReal _ v x), gaussianPDFReal_mul_gaussianPDFReal y hu hv]
  rw [integral_const_mul, integral_gaussianPDFReal_eq_one _ (normalPostVar_ne_zero hu hv), mul_one]

private theorem pow_step {w : ℝ → ℝ} {v : ℝ≥0} (hv : v ≠ 0)
    (hw : ∀ᵐ z : ℝ, w z ≠ 0) {c : ℝ} (hc : c ≠ 0)
    (he : ∀ y, normalizer w v y = c * w y) (k : ℕ) (y x : ℝ) :
    successive (step w v) k y x =
      gaussianPDFReal y ((k + 1 : ℕ) * v) x * w x / (c ^ (k + 1) * w y) := by
  induction k generalizing y x with
  | zero => simp [successive, step, he]
  | succ k ih =>
    have hkv : ((k + 1 : ℕ) : ℝ≥0) * v ≠ 0 := mul_ne_zero (by positivity) hv
    have hvar : ((k + 1 : ℕ) : ℝ≥0) * v + v = ((k + 1 + 1 : ℕ) : ℝ≥0) * v := by
      push_cast
      ring
    rw [successive]
    calc
      _ = ∫ z, (gaussianPDFReal z v x * gaussianPDFReal y ((k + 1 : ℕ) * v) z) *
          (w x / (c ^ (k + 1 + 1) * w y)) := by
        apply integral_congr_ae
        filter_upwards [hw] with z hz
        rw [ih, step, he, pow_succ c (k + 1)]
        by_cases hy : w y = 0
        · simp [hy]
        · field_simp [hz, hy, hc]
      _ = _ := by rw [integral_mul_const, integral_transition hkv hv, hvar]; ring

private theorem affine_normalizer (a b : ℝ) (v : ℝ≥0) (y : ℝ) :
    normalizer (fun x => a * x + b) v y = a * y + b := by
  have hi : Integrable (fun z : ℝ => z) (gaussianReal y v) :=
    (memLp_id_gaussianReal 1).integrable (by norm_num)
  unfold normalizer
  rw [integral_add (hi.const_mul a) (integrable_const b), integral_const_mul a (fun z : ℝ => z),
    integral_id_gaussianReal, integral_const]
  simp

private theorem scale_sq (k : ℕ) (σ : ℝ≥0) :
    (NNReal.sqrt (k + 1) * σ) ^ 2 = ((k + 1 : ℕ) : ℝ≥0) * σ ^ 2 := by
  rw [mul_pow, NNReal.sq_sqrt, Nat.cast_add_one]

/-- Multiplying the step standard deviation by `√(k+1)` is injective, so this rescaling
loses no scale parameter; all habitat parameters are left unchanged.

Sources: Schlägel and Lewis, *Robustness of movement models*, Definition 1 and Theorem 2.
https://doi.org/10.1007/s00285-016-1005-5. -/
theorem rescale_injective (k : ℕ) :
    Function.Injective (fun σ : ℝ≥0 => NNReal.sqrt (k + 1) * σ) := by
  intro σ ρ h
  exact mul_left_cancel₀ (by positivity : NNReal.sqrt ((k : ℝ≥0) + 1) ≠ 0) h

/-- The full-line affine-weight kernel after `k+1` steps equals one step at standard deviation
`√(k+1) σ`, with both affine coefficients unchanged. The standard deviation `σ` is nonzero
and `a*y+b ≠ 0` at the starting point. Integration is over the entire real line; for a
nonconstant affine weight this is a signed-kernel identity, not half-line Markov closure.

Hypotheses:
- The standard deviation satisfies `σ > 0`.
- The initial location satisfies `a*y+b ≠ 0`.

Sources: Schlägel and Lewis, *Robustness of movement models*, Appendix A, equations (24)–(28);
the full-line signed interpretation is derived here.
https://doi.org/10.1007/s00285-016-1005-5. -/
theorem affine_aggregation (a b : ℝ) {σ : ℝ≥0} (hσ : σ ≠ 0) (k : ℕ) (y x : ℝ)
    (hy : a * y + b ≠ 0) :
    successive (step (fun z => a * z + b) (σ ^ 2)) k y x =
      step (fun z => a * z + b) ((NNReal.sqrt (k + 1) * σ) ^ 2) y x := by
  have hw : ∀ᵐ z : ℝ, a * z + b ≠ 0 := by
    by_cases ha : a = 0
    · simpa [ha] using (Filter.Eventually.of_forall (p := fun _ : ℝ => a * y + b ≠ 0)
          (f := ae volume) fun _ => hy)
    · filter_upwards [volume.ae_ne (-b / a)] with z hz h
      apply hz
      apply (eq_div_iff ha).2
      linarith only [h, mul_comm a z]
  rw [pow_step (w := fun z => a * z + b) (pow_ne_zero 2 hσ) hw one_ne_zero
    (fun t => by simpa using affine_normalizer a b (σ ^ 2) t), step, affine_normalizer, scale_sq]
  simp

private theorem exp_normalizer (C a b : ℝ) (v : ℝ≥0) (y : ℝ) :
    normalizer (fun z => C * Real.exp (a * z + b)) v y =
      Real.exp ((v : ℝ) * a ^ 2 / 2) * (C * Real.exp (a * y + b)) := by
  have hm := congrFun (mgf_fun_id_gaussianReal (μ := y) (v := v)) a
  change (∫ z, Real.exp (a * z) ∂gaussianReal y v) = _ at hm
  simp only [normalizer, Real.exp_add, integral_const_mul, integral_mul_const, hm]
  rw [mul_comm y a]
  ring

/-- The `k+1`-step exponential habitat-selection density is one step at standard deviation
`√(k+1) σ`, leaving the weight `C exp(a x+b)` unchanged. The scale `σ` and the prefactor `C`
are positive (`σ` is nonnegative and nonzero); there is no spatial restriction.

Hypotheses:
- The weight prefactor satisfies `C > 0`.
- The standard deviation satisfies `σ > 0`.

Sources: Schlägel and Lewis, *Robustness of movement models*, Theorem 2 and Appendix A,
equations (29)–(30), https://doi.org/10.1007/s00285-016-1005-5. -/
theorem exponential_aggregation {C : ℝ} (hC : 0 < C) (a b : ℝ) {σ : ℝ≥0} (hσ : σ ≠ 0)
    (k : ℕ) (y x : ℝ) :
    successive (step (fun z => C * Real.exp (a * z + b)) (σ ^ 2)) k y x =
      step (fun z => C * Real.exp (a * z + b)) ((NNReal.sqrt (k + 1) * σ) ^ 2) y x := by
  rw [pow_step (w := fun z => C * Real.exp (a * z + b)) (pow_ne_zero 2 hσ)
    (Filter.Eventually.of_forall fun _ => mul_ne_zero hC.ne' (Real.exp_ne_zero _))
    (Real.exp_ne_zero _) (exp_normalizer C a b (σ ^ 2)), step, scale_sq, exp_normalizer,
    ← Real.exp_nat_mul]
  push_cast
  congr 3
  ring

/-- Exponential habitat weighting tilts the Gaussian step by shifting its mean to `y + a*v`
without changing its variance. In particular the prefactor and intercept cancel.

Hypotheses:
- The prefactor satisfies `C > 0`.
- The variance satisfies `v ≠ 0`.

Sources: Schlägel and Lewis, *Robustness of movement models*, Appendix A, equation (29)
and completion of the square, https://doi.org/10.1007/s00285-016-1005-5. -/
theorem exponential_step_eq_shift {C : ℝ} (hC : 0 < C) (a b : ℝ) {v : ℝ≥0} (hv : v ≠ 0)
    (y x : ℝ) : step (fun z => C * Real.exp (a * z + b)) v y x =
      gaussianPDFReal (y + a * v) v x := by
  have hv' : (v : ℝ) ≠ 0 := by exact_mod_cast hv
  rw [step, exp_normalizer, gaussianPDFReal, gaussianPDFReal]
  have h : -(x - y) ^ 2 / (2 * v) + (a * x + b) - ((v : ℝ) * a ^ 2 / 2 + (a * y + b)) =
      -(x - (y + a * v)) ^ 2 / (2 * v) := by field_simp; ring
  rw [← h]
  simp only [Real.exp_sub, Real.exp_add]
  field_simp [hC.ne', Real.exp_ne_zero]

private theorem measurable_normalizer {w : ℝ → ℝ} (hw : Measurable w) {v : ℝ≥0} (hv : v ≠ 0) :
    Measurable (normalizer w v) := by
  have hm : Measurable (fun p : ℝ × ℝ => gaussianPDFReal p.1 v p.2 * w p.2) :=
    (measurable_uncurry_gaussianPDFReal.comp
      (measurable_fst.prodMk (measurable_const.prodMk measurable_snd))).mul (hw.comp measurable_snd)
  have h := hm.stronglyMeasurable.integral_prod_right' (ν := (volume : Measure ℝ))
  change Measurable (fun y => ∫ z, w z ∂gaussianReal y v)
  simpa only [integral_gaussianReal_eq_integral_smul hv, smul_eq_mul] using h.measurable

private theorem density_ratio {w : ℝ → ℝ} {v : ℝ≥0} (hv : v ≠ 0) (y x : ℝ)
    (hx : w x ≠ 0) (hZ : normalizer w v y ≠ 0) (hZ' : normalizer w (v + v) y ≠ 0) :
    successive (step w v) 1 y x / step w (v + v) y x =
      (normalizer w (v + v) y / normalizer w v y) *
        ∫ z, w z / normalizer w v z ∂gaussianReal
          (((v : ℝ) * x + v * y) / (v + v)) (v * v / (v + v)) := by
  have hs : v + v ≠ 0 := (add_pos (pos_iff_ne_zero.mpr hv) (pos_iff_ne_zero.mpr hv)).ne'
  have hb : v * v / (v + v) ≠ 0 := div_ne_zero (mul_ne_zero hv hv) hs
  have hk := (gaussianPDFReal_pos y (v + v) x hs).ne'
  rw [integral_gaussianReal_eq_integral_smul hb]
  simp only [successive, step, smul_eq_mul]
  let K := gaussianPDFReal y (v + v) x
  have heq (z : ℝ) : (gaussianPDFReal z v x * w x / normalizer w v z) *
      (gaussianPDFReal y v z * w z / normalizer w v y) =
      (K * w x / normalizer w v y) * (gaussianPDFReal
        (((v : ℝ) * x + v * y) / (v + v)) (v * v / (v + v)) z * (w z / normalizer w v z)) := by
    calc
      _ = (gaussianPDFReal z v x * gaussianPDFReal y v z) *
          (w x / normalizer w v y) * (w z / normalizer w v z) := by ring
      _ = _ := by
        rw [mul_comm (gaussianPDFReal z v x), gaussianPDFReal_mul_gaussianPDFReal y hv hv]
        simp only [K, normalPostMean, normalPostVar, add_comm (v * y : ℝ) (v * x)]
        ring
  simp_rw [heq]
  rw [integral_const_mul]
  change (K * w x / normalizer w v y * _) / (K * w x / normalizer w (v + v) y) = _
  have hK : K ≠ 0 := hk
  generalize (normalizer w v y) = a at hZ ⊢
  generalize (normalizer w (v + v) y) = b at hZ' ⊢
  field_simp [hZ, hZ', hK, hx]

private theorem small_variance_error {w : ℝ → ℝ} (hw : Differentiable ℝ w)
    (hd : Differentiable ℝ (deriv w)) {M L : ℝ} (hM : ∀ t, |deriv (deriv w) t| ≤ M)
    (hL : 0 < L) (hl : ∀ z, L ≤ w z) {v : ℝ≥0} (hv : v ≠ 0) (hv1 : (v : ℝ) ≤ 1)
    (y x : ℝ) : |successive (step w v) 1 y x / step w (v + v) y x - 1| ≤
      (3 * (M / L) * (1 + M / L) + M / L) * v := by
  let A := M / L
  have hm₀ : 0 ≤ M := (abs_nonneg _).trans (hM 0)
  have hA : 0 ≤ A := div_nonneg hm₀ hL.le
  have hmean s t := gaussianReal_integrable_mean_error hw hd hM t s
  have hZ (s : ℝ≥0) (t : ℝ) : L ≤ normalizer w s t := by
    simpa [normalizer] using integral_mono (μ := gaussianReal t s) (integrable_const L)
      (hmean s t).1 hl
  let μ := gaussianReal (((v : ℝ) * x + v * y) / (v + v)) (v * v / (v + v))
  let r (t : ℝ) := w t / normalizer w v t
  let Q := normalizer w (v + v) y / normalizer w v y
  have hratio := density_ratio hv y x (hL.trans_le (hl x)).ne' (hL.trans_le (hZ v y)).ne'
    (hL.trans_le (hZ (v + v) y)).ne'
  change successive (step w v) 1 y x / step w (v + v) y x = Q * ∫ z, r z ∂μ at hratio
  have hr (t : ℝ) : |r t - 1| ≤ A * v := by
    have hp := hL.trans_le (hZ v t)
    rw [show r t - 1 = (w t - normalizer w v t) / normalizer w v t from div_sub_one hp.ne',
      abs_div, abs_of_pos hp, abs_sub_comm]
    calc
      _ ≤ (M * v) / L := div_le_div₀ (by positivity) (hmean v t).2 hL (hZ v t)
      _ = _ := by dsimp [A]; ring
  have hq : |Q - 1| ≤ 3 * A * v := by
    have hp := hL.trans_le (hZ v y)
    rw [show Q - 1 = (normalizer w (v + v) y - normalizer w v y) / normalizer w v y from
      div_sub_one hp.ne', abs_div, abs_of_pos hp]
    have he : |normalizer w (v + v) y - normalizer w v y| ≤ 3 * (M * v) := by
      have h₁ := (hmean (v + v) y).2
      have h₂ := (hmean v y).2
      change |normalizer w (v + v) y - w y| ≤ M * ((v : ℝ) + v) at h₁
      change |normalizer w v y - w y| ≤ M * v at h₂
      rw [abs_sub_comm] at h₂
      linarith [abs_sub_le (normalizer w (v + v) y) (w y) (normalizer w v y)]
    calc
      _ ≤ (3 * (M * v)) / L := div_le_div₀ (by positivity) he hL (hZ v y)
      _ = _ := by dsimp [A]; ring
  have hmeas : Measurable r :=
    hw.continuous.measurable.div (measurable_normalizer hw.continuous.measurable hv)
  have hri : Integrable (fun t => r t - 1) μ :=
    (integrable_const (A * v)).mono' (hmeas.sub measurable_const).aestronglyMeasurable
      (.of_forall hr)
  have hri' : Integrable r μ := by
    convert hri.add (integrable_const (1 : ℝ)) using 1
    ext z
    change r z = r z - 1 + 1
    ring
  have hi : |(∫ z, r z ∂μ) - 1| ≤ A * v := by
    have h := norm_integral_le_of_norm_le_const (μ := μ) (f := fun z => r z - 1) (.of_forall hr)
    simpa [integral_sub hri' (integrable_const (1 : ℝ)), Real.norm_eq_abs] using h
  have hb : |∫ z, r z ∂μ| ≤ 1 + A := by
    have h := (abs_sub_le (∫ z, r z ∂μ) 1 0)
    simp only [sub_zero, abs_one] at h
    linarith [mul_le_mul_of_nonneg_left hv1 hA]
  rw [hratio]
  calc
    _ = |(Q - 1) * (∫ z, r z ∂μ) + ((∫ z, r z ∂μ) - 1)| := by congr 1; ring
    _ ≤ |Q - 1| * |∫ z, r z ∂μ| + |(∫ z, r z ∂μ) - 1| := by
      simpa only [abs_mul] using abs_add_le ((Q - 1) * ∫ z, r z ∂μ) ((∫ z, r z ∂μ) - 1)
    _ ≤ (3 * A * v) * (1 + A) + A * v :=
      add_le_add (mul_le_mul hq hb (abs_nonneg _) (by positivity)) hi
    _ = _ := by dsimp [A]; ring

/-- Two-step asymptotic robustness. The weight `w` and its first derivative are differentiable
on the whole real line; `|w''| ≤ M` everywhere and `w ≥ L` everywhere for a constant `L > 0`.
For fixed `ω > 0` set `σ = √(ωτ)`. For all sufficiently small positive sampling intervals `τ`,
the ratio of the two-step density to one step at scale `√2 σ` differs from one by at most `Cτ`.
Both `C > 0` and the cutoff are independent of the start and endpoint. No upper bound on `w`
and no continuity of its second derivative are needed. This lower-bound-only, small-`τ`
formulation is derived here. Appendix B uses two-sided bounds `0 < L ≤ w ≤ U` for its
all-positive-`τ` estimate.

Hypotheses:
- The function `w : ℝ → ℝ` is differentiable everywhere.
- Its derivative is differentiable everywhere.
- At every location `t`, the absolute second derivative is bounded by `M`.
- The common lower bound satisfies `L > 0`.
- At every location `z`, the weight satisfies `L ≤ w z`.
- The fixed diffusion parameter satisfies `ω > 0`.

Sources: Schlägel and Lewis, *Robustness of movement models*, Theorem 3 and Appendix B,
equations (31)–(42), https://doi.org/10.1007/s00285-016-1005-5. -/
theorem two_step_asymptotic_robustness {w : ℝ → ℝ} (hw : Differentiable ℝ w)
    (hd : Differentiable ℝ (deriv w)) {M L : ℝ} (hM : ∀ t, |deriv (deriv w) t| ≤ M)
    (hL : 0 < L) (hl : ∀ z, L ≤ w z) {ω : ℝ≥0} (hω : 0 < ω) :
    ∃ C ε : ℝ, 0 < C ∧ 0 < ε ∧ ∀ τ : ℝ≥0, 0 < τ → (τ : ℝ) < ε → ∀ y x : ℝ,
      let σ := NNReal.sqrt (ω * τ)
      |successive (step w (σ ^ 2)) 1 y x / step w ((NNReal.sqrt 2 * σ) ^ 2) y x - 1| ≤ C * τ := by
  let B := 3 * (M / L) * (1 + M / L) + M / L
  have hω' : (0 : ℝ) < ω := by exact_mod_cast hω
  have hm₀ : 0 ≤ M := (abs_nonneg _).trans (hM 0)
  have hB : 0 ≤ B := by dsimp [B]; positivity
  refine ⟨B * ω + 1, 1 / ω, by positivity, by positivity, ?_⟩
  intro τ hτ ht y x
  have hv : ((ω * τ : ℝ≥0) : ℝ) ≤ 1 := by
    simpa [mul_comm] using ((lt_div_iff₀ hω').mp ht).le
  have h := small_variance_error hw hd hM hL hl (mul_pos hω hτ).ne' hv y x
  simp only [mul_pow, NNReal.sq_sqrt, two_mul]
  change _ ≤ B * ((ω : ℝ) * τ) at h
  calc
    _ ≤ B * ((ω : ℝ) * τ) := h
    _ ≤ _ := by
      rw [← mul_assoc]
      exact mul_le_mul_of_nonneg_right (le_add_of_nonneg_right zero_le_one) τ.2

/-- At nonzero variance and a nonzero Gaussian mean weight at the starting point, the
full-line step density has integral one, including when the weight takes both signs.

Hypotheses:
- The variance satisfies `v ≠ 0`.
- The Gaussian mean weight at `y` is nonzero.

Sources: Schlägel and Lewis, *Robustness of movement models*, equation (14).
https://doi.org/10.1007/s00285-016-1005-5. -/
theorem step_integral {w : ℝ → ℝ} {v : ℝ≥0} (hv : v ≠ 0) {y : ℝ}
    (hy : normalizer w v y ≠ 0) : ∫ x, step w v y x = 1 := by
  have h := integral_gaussianReal_eq_integral_smul (μ := y) (f := w) hv
  change normalizer w v y = ∫ z, gaussianPDFReal y v z * w z at h
  simp only [step, integral_div, ← h, div_self hy]

/-- For a nonzero variance and an affine weight nonzero at the start `y`, the full-line
normalized density is nonnegative everywhere exactly when the slope is zero.

Hypotheses:
- The variance satisfies `v ≠ 0`.
- The initial location satisfies `a*y+b ≠ 0`.

Sources: Schlägel and Lewis, *Robustness of movement models*, discussion of equation (23);
the characterization on the whole line is derived here.
https://doi.org/10.1007/s00285-016-1005-5. -/
theorem affine_nonnegative_iff {a b y : ℝ} {v : ℝ≥0} (hv : v ≠ 0) (hy : a * y + b ≠ 0) :
    (∀ x, 0 ≤ step (fun t => a * t + b) v y x) ↔ a = 0 := by
  constructor
  · intro h
    by_contra ha
    let x := (-(a * y + b) - b) / a
    have hx : a * x + b = -(a * y + b) := by dsimp [x]; field_simp; ring
    have hf := h x
    rw [step, affine_normalizer, hx, mul_neg, neg_div, mul_div_cancel_right₀ _ hy] at hf
    linarith [gaussianPDFReal_pos y v x hv]
  · rintro rfl x
    have hb : b ≠ 0 := by simpa using hy
    rw [step, affine_normalizer]
    simpa only [zero_mul, zero_add, mul_div_cancel_right₀ _ hb] using gaussianPDFReal_nonneg y v x

private def positivePart (z : ℝ) := max z 0

private theorem positivePart_le_mean (y : ℝ) (v : ℝ≥0) :
    positivePart y ≤ normalizer positivePart v y := by
  have hi : Integrable (fun z : ℝ => z) (gaussianReal y v) :=
    (memLp_id_gaussianReal 1).integrable (by norm_num)
  apply max_le
  · calc
      y = ∫ z, z ∂gaussianReal y v := integral_id_gaussianReal.symm
      _ ≤ _ := integral_mono hi hi.pos_part (fun z => le_max_left z 0)
  · exact integral_nonneg fun z => le_max_right z 0

private theorem positivePart_normalizer_shift (y : ℝ) (v : ℝ≥0) :
    normalizer positivePart v y = ∫ z, positivePart (z + y) ∂gaussianReal 0 v := by
  have h : gaussianReal y v = (gaussianReal 0 v).map (· + y) := by
    rw [gaussianReal_map_add_const, zero_add]
  have hm : Measurable positivePart := measurable_id.max measurable_const
  rw [normalizer, h]
  exact integral_map (φ := fun z : ℝ => z + y) (by fun_prop) hm.aestronglyMeasurable

private theorem positivePart_normalizer_two {y : ℝ} (hy : 0 ≤ y) :
    normalizer positivePart 2 y ≤ Real.sqrt 2 * normalizer positivePart 1 y := by
  let s := Real.sqrt 2
  have hs : 0 < s := Real.sqrt_pos.2 (by norm_num)
  have hs1 : 1 ≤ s := Real.one_le_sqrt.2 (by norm_num)
  have hs2 : s ^ 2 = 2 := Real.sq_sqrt (by norm_num)
  have hmap : (gaussianReal 0 1).map (s * ·) = gaussianReal 0 2 := by
    rw [gaussianReal_map_const_mul, mul_zero, mul_one]
    congr 1
    exact Subtype.ext hs2
  rw [positivePart_normalizer_shift, positivePart_normalizer_shift, ← hmap,
    integral_map (by fun_prop) (by dsimp [positivePart]; fun_prop), ← integral_const_mul]
  have hi : Integrable (fun z : ℝ => z) (gaussianReal 0 1) :=
    (memLp_id_gaussianReal 1).integrable (by norm_num)
  refine integral_mono (((hi.const_mul s).add (integrable_const y)).pos_part)
    ((hi.add (integrable_const y)).pos_part.const_mul s) (fun z => ?_)
  change max (s * z + y) 0 ≤ s * max (z + y) 0
  rw [mul_max_of_nonneg _ _ hs.le, mul_zero]
  exact max_le_max_right 0 (by nlinarith [mul_le_mul_of_nonneg_right hs1 hy])

private theorem bridge_positive_mass :
    (gaussianReal (1/16) (1/2)).real (Set.Ioi 0) ≤ 5/8 := by
  have hbound t : ‖gaussianPDFReal 0 1 t‖ ≤ 1 := by
    rw [Real.norm_eq_abs, abs_of_nonneg (gaussianPDFReal_nonneg ..), gaussianPDFReal]
    have h₁ : 1 ≤ Real.sqrt (2 * Real.pi * ((1 : ℝ≥0) : ℝ)) :=
      Real.one_le_sqrt.mpr (by norm_num; linarith [Real.two_le_pi])
    have he : Real.exp (-(t - 0) ^ 2 / (2 * ((1 : ℝ≥0) : ℝ))) ≤ 1 := by
      apply Real.exp_le_one_iff.mpr
      exact div_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr (sq_nonneg _)) (by norm_num)
    exact (mul_le_mul_of_nonneg_right (inv_le_one_of_one_le₀ h₁) (Real.exp_pos _).le).trans
      (by rwa [one_mul])
  have hl (t : ℝ) : |cdf (gaussianReal 0 1) t - 1/2| ≤ |t| := by
    have hc : Convex ℝ (Set.univ : Set ℝ) := convex_univ
    have h := hc.norm_image_sub_le_of_norm_hasDerivWithin_le
      (fun z _ => (hasDerivAt_stdNormal_cdf z).hasDerivWithinAt) (fun z _ => hbound z)
      (Set.mem_univ 0) (Set.mem_univ t)
    simpa [cdf_gaussianReal_zero, Real.norm_eq_abs] using h
  rw [← Set.compl_Iic, measureReal_compl measurableSet_Iic, probReal_univ, ← cdf_eq_real,
    cdf_gaussianReal_eq_std _ _ (by norm_num)]
  norm_num only [NNReal.coe_div, NNReal.coe_one, NNReal.coe_ofNat, zero_sub]
  have hs : (1/2 : ℝ) ≤ Real.sqrt (1/2) := by
    nlinarith [Real.sq_sqrt (by norm_num : 0 ≤ (1/2 : ℝ)), Real.sqrt_nonneg (1/2)]
  have h := hl (-(1/16) / Real.sqrt (1/2))
  rw [abs_div, abs_neg, abs_of_nonneg (by norm_num : 0 ≤ (1/16 : ℝ)),
    abs_of_nonneg (Real.sqrt_nonneg _)] at h
  have ht : (1/16 : ℝ) / Real.sqrt (1/2) ≤ 1/8 := by
    apply (div_le_iff₀ (by positivity)).2
    linarith
  linarith [(abs_le.mp (h.trans ht)).1]

/-- On the positive half-line with `w(x)=x` and standard deviation one, two steps need not
agree with one step at standard deviation `√2`. At the positive start and endpoint `1/16`,
the two-step density is strictly smaller. Extending the weight by zero on the nonpositive
half-line implements both the restricted normalizer and the restricted intermediate integral.
This explicit witness refutes the specified rescaling. The rounded comparison at `y=1/2, x=1`
is a separate numerical illustration; it is not the witness in this theorem.

Sources: Schlägel and Lewis, *Robustness of movement models*, equation (14) for the model and
Appendix A, equations (24)–(28) for the full-line calculation. This half-line counterexample
is derived here, not asserted by that calculation.
https://doi.org/10.1007/s00285-016-1005-5. -/
theorem positive_half_line_witness :
    successive (step (fun z : ℝ => max z 0) 1) 1 (1/16) (1/16) <
      step (fun z : ℝ => max z 0) 2 (1/16) (1/16) := by
  let y : ℝ := 1/16
  have hy : 0 < y := by norm_num [y]
  have hw : 0 < positivePart y := hy.trans_le (le_max_left ..)
  have hZ (v : ℝ≥0) := hw.trans_le (positivePart_le_mean y v)
  let μ := gaussianReal y (1/2)
  let r (z : ℝ) := positivePart z / normalizer positivePart 1 z
  have hr {z : ℝ} : 0 ≤ r z := div_nonneg (le_max_right ..)
    ((le_max_right ..).trans (positivePart_le_mean z 1))
  have hI : ∫ z, r z ∂μ ≤ μ.real (Set.Ioi 0) := by
    rw [← integral_indicator_one (μ := μ) measurableSet_Ioi]
    refine integral_mono_of_nonneg (.of_forall fun _ => hr)
      ((integrable_const (1 : ℝ)).indicator measurableSet_Ioi) (.of_forall fun z => ?_)
    by_cases hz : 0 < z
    · rw [Set.indicator_of_mem hz, Pi.one_apply]
      exact (div_le_one (hz.trans_le ((le_max_left ..).trans (positivePart_le_mean z 1)))).2
        (positivePart_le_mean z 1)
    · have hz' : z ∉ Set.Ioi (0 : ℝ) := hz
      rw [Set.indicator_of_notMem hz']
      simp [r, positivePart, max_eq_right (le_of_not_gt hz)]
  have he := density_ratio (w := positivePart) (v := 1) one_ne_zero y y hw.ne'
    (hZ 1).ne' (hZ _).ne'
  norm_num [← two_mul] at he
  change successive (step positivePart 1) 1 y y / step positivePart 2 y y =
    _ * ∫ z, r z ∂μ at he
  have hQ : normalizer positivePart 2 y / normalizer positivePart 1 y ≤ 3/2 := by
    apply (div_le_iff₀ (hZ 1)).2
    exact (positivePart_normalizer_two hy.le).trans (mul_le_mul_of_nonneg_right
      (Real.sqrt_le_iff.mpr ⟨by norm_num, by norm_num⟩) (hZ 1).le)
  have hcoarse : 0 < step positivePart 2 y y :=
    div_pos (mul_pos (gaussianPDFReal_pos _ _ _ (by norm_num)) hw) (hZ 2)
  change successive (step positivePart 1) 1 y y < step positivePart 2 y y
  apply (div_lt_one hcoarse).mp
  rw [he]
  refine lt_of_le_of_lt (mul_le_mul hQ (hI.trans bridge_positive_mass)
    (integral_nonneg fun _ => hr) (by norm_num)) ?_
  norm_num

private noncomputable def retention (z : ℝ) := positivePart z / normalizer positivePart 1 z

private noncomputable def bridgeMean (m : ℝ) := ∫ z, retention z ∂gaussianReal m (1/2)

private theorem retention_mem (z : ℝ) : 0 ≤ retention z ∧ retention z ≤ 1 := by
  have h := positivePart_le_mean z 1
  have h₀ : 0 ≤ positivePart z := le_max_right ..
  exact ⟨div_nonneg h₀ (h₀.trans h), div_le_one_of_le₀ h (h₀.trans h)⟩

private theorem retention_atTop : Tendsto retention atTop (𝓝 1) := by
  let C := normalizer positivePart 1 0
  have hi : Integrable (fun z : ℝ => z) (gaussianReal 0 1) :=
    (memLp_id_gaussianReal 1).integrable (by norm_num)
  have hc : 0 ≤ C := integral_nonneg fun z => le_max_right z 0
  have hupper (y : ℝ) (hy : 0 < y) : normalizer positivePart 1 y ≤ y + C := by
    rw [positivePart_normalizer_shift]
    have h : (∫ z, positivePart (z + y) ∂gaussianReal 0 1) ≤
        ∫ z, y + positivePart z ∂gaussianReal 0 1 := by
      apply integral_mono ((hi.add (integrable_const y)).pos_part)
        ((integrable_const y).add hi.pos_part)
      intro z
      apply max_le
      · linarith [le_max_left z 0]
      · linarith [le_max_right z 0]
    simpa [positivePart, C, normalizer, integral_add (integrable_const y) hi.pos_part] using h
  have hlim : Tendsto (fun y : ℝ => 1 - C / y) atTop (𝓝 1) := by
    simpa using (tendsto_const_nhds (x := (1 : ℝ))).sub (tendsto_id.const_div_atTop C)
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' hlim tendsto_const_nhds ?_
    (.of_forall fun z => (retention_mem z).2)
  filter_upwards [eventually_gt_atTop (0 : ℝ)] with y hy
  have hz := positivePart_le_mean y 1
  have hw : positivePart y = y := max_eq_left hy.le
  rw [hw] at hz
  have hd := hy.trans_le hz
  have hh : (normalizer positivePart 1 y - y) / normalizer positivePart 1 y ≤ C / y :=
    div_le_div₀ hc (by linarith [hupper y hy]) hy hz
  rw [sub_div, div_self hd.ne'] at hh
  change 1 - C / y ≤ positivePart y / normalizer positivePart 1 y
  rw [hw]
  linarith

private theorem bridgeMean_atTop : Tendsto bridgeMean atTop (𝓝 1) := by
  have hm : Measurable retention :=
    (measurable_id.max measurable_const).div (measurable_normalizer
      (w := positivePart) (measurable_id.max measurable_const) one_ne_zero)
  have hshift (m : ℝ) : bridgeMean m = ∫ z, retention (z + m) ∂gaussianReal 0 (1/2) := by
    have h : gaussianReal m (1/2) = (gaussianReal 0 (1/2)).map (· + m) := by
      rw [gaussianReal_map_add_const, zero_add]
    rw [bridgeMean, h]
    exact integral_map (φ := fun z : ℝ => z + m) (by fun_prop) hm.aestronglyMeasurable
  simp_rw [show bridgeMean = _ from funext hshift]
  have h := tendsto_integral_filter_of_dominated_convergence
    (μ := gaussianReal 0 (1/2)) (l := (atTop : Filter ℝ))
    (F := fun m z => retention (z + m)) (f := fun _ => (1 : ℝ)) (fun _ => (1 : ℝ))
    (.of_forall fun m => (hm.comp (measurable_id.add_const m)).aestronglyMeasurable)
    (.of_forall fun m => .of_forall fun z => by
      simpa only [Real.norm_eq_abs, abs_of_nonneg (retention_mem _).1] using (retention_mem (z+m)).2)
    (integrable_const _) (.of_forall fun z => retention_atTop.comp
      (tendsto_atTop_add_const_left _ z tendsto_id))
  simpa using h

private theorem bridgeMean_small : bridgeMean (1/16) ≤ 5/8 := by
  refine le_trans ?_ bridge_positive_mass
  rw [← integral_indicator_one (μ := gaussianReal (1/16) (1/2)) measurableSet_Ioi]
  apply integral_mono_of_nonneg (.of_forall fun z => (retention_mem z).1)
    ((integrable_const (1 : ℝ)).indicator measurableSet_Ioi)
  apply Filter.Eventually.of_forall
  intro z
  by_cases hz : z ∈ Set.Ioi (0 : ℝ)
  · rw [Set.indicator_of_mem hz, Pi.one_apply]; exact (retention_mem _).2
  · rw [Set.indicator_of_notMem hz]
    simp [retention, positivePart, max_eq_right (le_of_not_gt hz)]

private theorem half_two {y x : ℝ} (hy : 0 < y) (hx : 0 < x) :
    successive (step positivePart 1) 1 y x =
      gaussianPDFReal y 2 x * (x / normalizer positivePart 1 y) * bridgeMean ((x+y)/2) := by
  have hz v := hy.trans_le ((le_max_left y 0).trans (positivePart_le_mean y v))
  have hw : positivePart x = x := max_eq_left hx.le
  have h := density_ratio (w := positivePart) (v := 1) one_ne_zero y x (hw ▸ hx.ne')
    (hz 1).ne' (hz _).ne'
  norm_num only [one_add_one_eq_two, NNReal.coe_one, one_mul] at h
  change _ / step positivePart 2 y x = _ * bridgeMean ((x + y) / 2) at h
  have hp : 0 < step positivePart 2 y x := div_pos
    (mul_pos (gaussianPDFReal_pos _ _ _ (by norm_num)) (hw ▸ hx)) (hz 2)
  rw [div_eq_iff hp.ne', step, hw] at h
  rw [h]
  field_simp [(hz 1).ne', (hz 2).ne']

private theorem pdf_diag (v : ℝ≥0) (s : ℝ) : gaussianPDFReal s v s = gaussianPDFReal 0 v 0 := by
  simp [gaussianPDFReal]

private theorem pdf_right (v : ℝ≥0) (s d : ℝ) :
    gaussianPDFReal s v (s+d) = gaussianPDFReal 0 v d := by simp [gaussianPDFReal]

private theorem pdf_left (v : ℝ≥0) (s d : ℝ) :
    gaussianPDFReal (s+d) v s = gaussianPDFReal 0 v d := by simp [gaussianPDFReal]

-- A one-step Gaussian with any endpoint weight has a cross-product ratio depending only on
-- the separation of the two sites. Keeping the constants multiplied through avoids requiring
-- that the proposed weights or their normalizers be nonzero.
private theorem stationary_square (v : ℝ≥0) (w : ℝ → ℝ) (s d : ℝ) :
    gaussianPDFReal 0 v d ^ 2 * (step w v s s * step w v (s+d) (s+d)) =
      gaussianPDFReal 0 v 0 ^ 2 * (step w v s (s+d) * step w v (s+d) s) := by
  simp only [step, pdf_diag, pdf_right, pdf_left]
  ring

private theorem bridge_square {v : ℝ≥0} {w : ℝ → ℝ}
    (h : ∀ y > 0, ∀ x > 0, successive (step positivePart 1) 1 y x = step w v y x)
    {s d : ℝ} (hs : 0 < s) (hd : 0 < d) :
    (gaussianPDFReal 0 v d ^ 2 * gaussianPDFReal 0 2 0 ^ 2) * (bridgeMean s * bridgeMean (s+d)) =
      (gaussianPDFReal 0 v 0 ^ 2 * gaussianPDFReal 0 2 d ^ 2) * (bridgeMean (s+d/2)) ^ 2 := by
  have ht := add_pos hs hd
  have z₁ := hs.trans_le ((le_max_left s 0).trans (positivePart_le_mean s 1))
  have z₂ := ht.trans_le ((le_max_left (s+d) 0).trans (positivePart_le_mean (s+d) 1))
  have e := stationary_square v w s d
  rw [← h s hs s hs, ← h (s+d) ht (s+d) ht, ← h s hs (s+d) ht, ← h (s+d) ht s hs,
    half_two hs hs, half_two ht ht, half_two hs ht, half_two ht hs,
    pdf_diag, pdf_diag, pdf_right, pdf_left] at e
  rw [show (s+s)/2 = s by ring, show ((s+d)+(s+d))/2 = s+d by ring,
    show ((s+d)+s)/2 = s+d/2 by ring, show (s+(s+d))/2 = s+d/2 by ring] at e
  apply mul_right_cancel₀ (mul_ne_zero (div_ne_zero hs.ne' z₁.ne') (div_ne_zero ht.ne' z₂.ne'))
  linear_combination e

/-- The unit-variance, linearly weighted transition on the positive half-line has no one-step
Gaussian representation after two steps: no positive replacement variance and no fixed
endpoint weight can agree at all positive starts and endpoints. In particular allowing an
arbitrary new affine slope and intercept cannot produce a parameter map of degree two.
The original weight is `x` on the positive half-line and zero outside. A proposed half-line
weight is likewise represented by its zero extension; even unrestricted alternatives `w`
are ruled out. The argument uses the one-step four-density identity, not rounded samples.

Sources: Schlägel and Lewis, *Robustness of movement models*, Definition 1 and equation (14)
for the family. Nonrepresentability for arbitrary replacement parameters is derived here.
https://doi.org/10.1007/s00285-016-1005-5. -/
theorem positive_half_line_not_closed :
    ¬ ∃ (v : ℝ≥0) (w : ℝ → ℝ), v ≠ 0 ∧ ∀ y > 0, ∀ x > 0,
      successive (step (fun z : ℝ => max z 0) 1) 1 y x = step w v y x := by
  rintro ⟨v, w, hv, h⟩
  have hm (s d : ℝ) (hs : 0 < s) (hd : 0 < d) :
      bridgeMean s * bridgeMean (s+d) = bridgeMean (s+d/2) ^ 2 := by
    let A := gaussianPDFReal 0 v d ^ 2 * gaussianPDFReal 0 2 0 ^ 2
    let B := gaussianPDFReal 0 v 0 ^ 2 * gaussianPDFReal 0 2 d ^ 2
    have ha : 0 < A := mul_pos (sq_pos_of_pos (gaussianPDFReal_pos _ _ _ hv))
      (sq_pos_of_pos (gaussianPDFReal_pos _ _ _ (by norm_num)))
    have hf (b : ℝ) : Tendsto (fun t : ℝ => bridgeMean (t+b)) atTop (𝓝 1) :=
      bridgeMean_atTop.comp (tendsto_atTop_add_const_right _ b tendsto_id)
    have h₁ := (tendsto_const_nhds (x := A)).mul (bridgeMean_atTop.mul (hf d))
    have h₂ := (tendsto_const_nhds (x := B)).mul ((hf (d/2)).pow 2)
    have he : A = B := by
      have e := tendsto_nhds_unique_of_eventuallyEq h₁ h₂
        ((eventually_gt_atTop (0 : ℝ)).mono fun t ht => bridge_square h ht hd)
      simpa only [one_mul, mul_one, one_pow] using e
    have eqn := bridge_square h hs hd
    change A * _ = B * _ at eqn
    rw [← he] at eqn
    exact mul_left_cancel₀ ha.ne' eqn
  let s : ℝ := 1/16
  have ht := bridgeMean_atTop.comp (tendsto_atTop_add_const_left _ s tendsto_id)
  have hh := bridgeMean_atTop.comp (tendsto_atTop_add_const_left _ s
    (tendsto_id.atTop_div_const (by norm_num : (0 : ℝ) < 2)))
  have he := tendsto_nhds_unique_of_eventuallyEq ((tendsto_const_nhds (x := bridgeMean s)).mul ht)
    (hh.pow 2) ((eventually_gt_atTop (0 : ℝ)).mono fun d hd => hm s d (by norm_num [s]) hd)
  have hone : bridgeMean (1/16) = 1 := by simpa [s] using he
  linarith [bridgeMean_small]

end StepSelection
