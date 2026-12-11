/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import MathlibExt.Geometry.Euclidean.BallCapVolume
public import Mathlib.Analysis.Normed.Module.Normalize
public import Mathlib.Probability.ConditionalProbability
public import Mathlib.MeasureTheory.Constructions.Pi
public import Mathlib.MeasureTheory.Measure.Prod
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith

/-!
# Selectivity of a linear threshold neuron

A stimulus is detected strictly above the threshold; equality counts as silence. Fixing a
relevant stimulus leaves the background law unchanged, since the samples are independent.
-/

@[expose] public section

open MeasureTheory ProbabilityTheory Metric Set NormedSpace
open scoped RealInnerProductSpace ENNReal

namespace ThresholdNeuron

local notation "V" n:arg => EuclideanSpace ℝ (Fin n)

/-- In dimension `n`, the stimulus law is Lebesgue measure restricted to the closed unit ball
and divided by its volume.
Sources: Tyukin et al., *High-Dimensional Brain*, Theorem 1, https://doi.org/10.1007/s11538-018-0415-5. -/
noncomputable def stimulusLaw (n : ℕ) : Measure (V n) :=
  ProbabilityTheory.cond volume (closedBall 0 1)

instance (n : ℕ) : IsProbabilityMeasure (stimulusLaw n) :=
  cond_isProbabilityMeasure_of_finite (measure_closedBall_pos volume _ one_pos).ne'
    measure_closedBall_lt_top.ne

private theorem stimulusLaw_real (n : ℕ) (s : Set (V n)) :
    (stimulusLaw n).real s = volume.real (closedBall 0 1 ∩ s) /
      volume.real (closedBall (0 : V n) 1) := by
  simp [measureReal_def, stimulusLaw, cond_apply measurableSet_closedBall, ENNReal.toReal_mul,
    div_eq_inv_mul]

private theorem silent_probability {n : ℕ} (M : ℕ) (w : V n) {θ h : ℝ} (hw : w ≠ 0)
    (h₀ : 0 ≤ h) (h₁ : h ≤ 1) (hcut : h * ‖w‖ ≤ θ) :
    (1 - (1 - h ^ 2) ^ ((n : ℝ) / 2) / 2) ^ M ≤
      (Measure.pi fun _ : Fin M => stimulusLaw n).real {xs | ∀ i, ⟪w, xs i⟫_ℝ ≤ θ} := by
  let A := {x : V n | θ < ⟪w, x⟫_ℝ}
  have hA : MeasurableSet A := (isOpen_lt continuous_const
    (continuous_const.inner continuous_id)).measurableSet
  have hsub : A ⊆ {x | h < ⟪normalize w, x⟫_ℝ} := by
    intro x hx
    change θ < ⟪w, x⟫_ℝ at hx
    change h < ⟪normalize w, x⟫_ℝ
    rw [normalize, real_inner_smul_left, ← div_eq_inv_mul]
    exact (lt_div_iff₀ (norm_pos_iff.mpr hw)).2 (hcut.trans_lt hx)
  have hcap := InnerProductSpace.unitBall_cap_volume_ratio_le volume (normalize w)
    (norm_normalize hw) h₀ h₁
  rw [finrank_euclideanSpace, Fintype.card_fin] at hcap
  have hle := (measureReal_mono (μ := stimulusLaw n) hsub).trans
    ((stimulusLaw_real n _).le.trans hcap)
  have hbase := Real.rpow_le_one (show 0 ≤ 1 - h ^ 2 by
    nlinarith [mul_nonneg (sub_nonneg.mpr h₁) (by linarith : 0 ≤ 1 + h)])
    (by linarith [sq_nonneg h] : 1 - h ^ 2 ≤ 1) (show 0 ≤ (n : ℝ) / 2 by positivity)
  have hsil : 1 - (1 - h ^ 2) ^ ((n : ℝ) / 2) / 2 ≤ (stimulusLaw n).real Aᶜ := by
    rw [measureReal_compl hA]
    simpa using sub_le_sub_left hle 1
  have heq : {xs : Fin M → V n | ∀ i, ⟪w, xs i⟫_ℝ ≤ θ} = univ.pi (fun _ => Aᶜ) := by
    ext xs
    simp [Set.mem_pi, A]
  rw [heq, measureReal_def, Measure.pi_pi]
  simpa [measureReal_def] using pow_le_pow_left₀ (by linarith :
    0 ≤ 1 - (1 - h ^ 2) ^ ((n : ℝ) / 2) / 2) hsil M

/-- Fix weights `w`, a threshold `0 < θ < ‖w‖`, and a relevant stimulus `x` detected by `w`.
For `M` independent background stimuli uniform in the closed unit ball in dimension `n`,
the probability of detecting `x` and remaining silent on every background is at least
`(1 - (1 - (θ / ‖w‖)²)^(n / 2) / 2)^M`.
Sources: Tyukin et al., *High-Dimensional Brain*, Theorem 1(1), (15),
https://doi.org/10.1007/s11538-018-0415-5. -/
theorem selectivity_probability_ge {n : ℕ} (M : ℕ) (w x : V n) {θ : ℝ}
    (hθ : 0 < θ) (hw : θ < ‖w‖) (hx : θ < ⟪w, x⟫_ℝ) :
    (1 - (1 - (θ / ‖w‖) ^ 2) ^ ((n : ℝ) / 2) / 2) ^ M ≤
      (Measure.pi fun _ : Fin M => stimulusLaw n).real
        {xs | θ < ⟪w, x⟫_ℝ ∧ ∀ i, ⟪w, xs i⟫_ℝ ≤ θ} := by
  simp only [hx, true_and]
  have hp := hθ.trans hw
  exact silent_probability M w (norm_pos_iff.mp hp) (div_nonneg hθ.le hp.le)
    (div_le_one_of_le₀ hw.le hp.le) (by rw [div_mul_cancel₀ _ hp.ne'])

/-- For a relevant stimulus `x` and radius `D`, the parameter cylinder consists of weights
within distance strictly less than `D` of the normalized stimulus and thresholds in the closed
interval `[‖x‖ - 2D, ‖x‖ - D]`. At `x = 0` the normalized vector is taken to be zero.
Sources: Tyukin et al., *High-Dimensional Brain*, (16), https://doi.org/10.1007/s11538-018-0415-5. -/
noncomputable def parameterCylinder {n : ℕ} (x : V n) (D : ℝ) : Set (V n × ℝ) :=
  ball (normalize x) D ×ˢ Icc (‖x‖ - 2 * D) (‖x‖ - D)

/-- Every parameter pair in the cylinder detects the relevant stimulus strictly.
The relevant stimulus lies in the closed unit ball and its norm exceeds the positive radius `D`.
Sources: Tyukin et al., *High-Dimensional Brain*, Theorem 1(2), Appendix B,
https://doi.org/10.1007/s11538-018-0415-5. -/
theorem detects_of_mem_parameterCylinder {n : ℕ} {x w : V n} {D θ : ℝ}
    (hx : ‖x‖ ≤ 1) (hD : 0 < D) (hr : D < ‖x‖) (hp : (w, θ) ∈ parameterCylinder x D) :
    θ < ⟪w, x⟫_ℝ := by
  obtain ⟨hball, _, hθ⟩ := hp
  have hw : ‖w - normalize x‖ < D := by simpa [Metric.mem_ball, dist_eq_norm] using hball
  have hx' := hD.trans hr
  have hi : ⟪normalize x, x⟫_ℝ = ‖x‖ := by
    rw [normalize, real_inner_smul_left, real_inner_self_eq_norm_sq]
    field_simp
  have he := (abs_le.mp (abs_real_inner_le_norm (w - normalize x) x)).1
  rw [inner_sub_left, hi] at he
  have hlt := (mul_lt_mul_of_pos_right hw hx').trans_le (mul_le_of_le_one_right hD.le hx)
  change θ ≤ ‖x‖ - D at hθ
  linarith

/-- For every relevant stimulus and every positive radius, the parameter cylinder has positive
product Lebesgue volume (its threshold interval has length `D`).
Sources: Tyukin et al., *High-Dimensional Brain*, Remark 1, https://doi.org/10.1007/s11538-018-0415-5. -/
theorem parameterCylinder_volume_pos {n : ℕ} (x : V n) {D : ℝ} (hD : 0 < D) :
    0 < (volume.prod volume) (parameterCylinder x D) := by
  rw [parameterCylinder, Measure.prod_prod, Real.volume_Icc]
  exact ENNReal.mul_pos (measure_ball_pos volume _ hD).ne' (by
    rw [Ne, ENNReal.ofReal_eq_zero, not_le]; linarith)

private theorem reliability_of_count_le {z φ : ℝ} (hz : 0 < z) (hz' : z < 1)
    (hφ : 0 < φ) {M : ℕ} (hM : (M : ℝ) ≤ -Real.log φ * ((1 - z) / z)) :
    φ ≤ (1 - z) ^ M := by
  have h1 : 0 < 1 - z := sub_pos.mpr hz'
  have hl : -(z / (1 - z)) ≤ Real.log (1 - z) := by
    calc
      _ = 1 - (1 - z)⁻¹ := by field_simp; ring
      _ ≤ _ := Real.one_sub_inv_le_log_of_pos h1
  have hc : (M : ℝ) * z ≤ -Real.log φ * (1 - z) := by
    rw [← mul_div_assoc] at hM
    exact (le_div_iff₀ hz).mp hM
  apply (Real.log_le_log_iff hφ (pow_pos h1 _)).mp
  rw [Real.log_pow]
  refine le_trans ?_ (mul_le_mul_of_nonneg_left hl (Nat.cast_nonneg M))
  rw [mul_neg, ← mul_div_assoc, le_neg_comm, div_le_iff₀ h1]
  exact hc

/-- With `0 < θ < ‖w‖` and reliability `0 < φ < 1`, write
`α = log (‖w‖ / sqrt (‖w‖² - θ²))`. Then `α > 0`, and for every natural number of background
stimuli up to `floor (-log φ * (2 exp (α n) - 1))`, the lower bound in (15) is at least `φ`.
This is the integer capacity guarantee; it does not round a real-valued capacity upwards.
Sources: Tyukin et al., *High-Dimensional Brain*, Corollary 1, (18) and Appendix C, (34)–(35),
https://doi.org/10.1007/s11538-018-0415-5. -/
theorem capacity_lower_bound {n : ℕ} (w : V n) {θ φ : ℝ} (hθ : 0 < θ) (hw : θ < ‖w‖)
    (hφ : 0 < φ) (hφ' : φ < 1) :
    let α := Real.log (‖w‖ / Real.sqrt (‖w‖ ^ 2 - θ ^ 2))
    0 < α ∧ ∀ M : ℕ, M ≤ ⌊-Real.log φ * (2 * Real.exp (α * n) - 1)⌋₊ →
      φ ≤ (1 - (1 - (θ / ‖w‖) ^ 2) ^ ((n : ℝ) / 2) / 2) ^ M := by
  let r := Real.sqrt (‖w‖ ^ 2 - θ ^ 2)
  have hw' := hθ.trans hw
  have hs : 0 < ‖w‖ ^ 2 - θ ^ 2 := by nlinarith [mul_pos (sub_pos.mpr hw) (add_pos hw' hθ)]
  have hr : 0 < r := Real.sqrt_pos.2 hs
  have hrw : r < ‖w‖ := by
    apply (Real.sqrt_lt (by positivity) hw').2
    nlinarith [sq_pos_of_pos hθ]
  have hα := Real.log_pos ((one_lt_div hr).2 hrw)
  refine ⟨hα, fun M hM => ?_⟩
  let q := r / ‖w‖
  have hq : 0 < q := div_pos hr hw'
  have hq' : q ≤ 1 := (div_le_one hw').2 hrw.le
  have hfrac : 1 - (θ / ‖w‖) ^ 2 = (‖w‖ ^ 2 - θ ^ 2) / ‖w‖ ^ 2 := by
    field_simp; ring
  have hpow : (1 - (θ / ‖w‖) ^ 2) ^ ((n : ℝ) / 2) = q ^ n := by
    rw [hfrac, Real.rpow_div_two_eq_sqrt _ (by positivity), Real.rpow_natCast,
      Real.sqrt_div hs.le, Real.sqrt_sq hw'.le]
  have hexp : Real.exp (Real.log (‖w‖ / r) * n) = (q ^ n)⁻¹ := by
    rw [mul_comm, Real.exp_nat_mul, Real.exp_log (div_pos hw' hr), ← inv_pow]
    simp [q]
  change M ≤ ⌊-Real.log φ * (2 * Real.exp (Real.log (‖w‖ / r) * n) - 1)⌋₊ at hM
  rw [hexp] at hM
  have hp := pow_pos hq n
  have hp' := pow_le_one₀ hq.le hq' (n := n)
  have hcoef : 2 * (q ^ n)⁻¹ - 1 = (1 - q ^ n / 2) / (q ^ n / 2) := by
    field_simp; ring
  rw [hcoef] at hM
  have hM' := (Nat.cast_le.mpr hM : (M : ℝ) ≤ _).trans (Nat.floor_le (by
    apply mul_nonneg (neg_nonneg.mpr (Real.log_nonpos hφ.le hφ'.le))
    exact div_nonneg (by linarith) (by positivity)))
  rw [hpow]
  exact reliability_of_count_le (by positivity) (by linarith) hφ hM'

end ThresholdNeuron
