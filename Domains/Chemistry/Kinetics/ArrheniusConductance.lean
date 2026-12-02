/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import PhyslibExt.Chemistry.ReactingTransportPorts

/-!
# Arrhenius conductance on a temperature window

A single channel with constant prefactor `G₀ > 0`, activation energy per carrier `Eₐ`, and
Boltzmann constant `k_B > 0` models conductance on a window `[T₁, T₂]` with `0 < T₁ ≤ T₂`.
The formula below extends to all real inputs using Lean's total division. In particular, its
value at zero temperature is not a physical prediction. The limit at high temperature is a
property of the extended formula, not an extrapolation justified by a finite-window fit.

In the reciprocal-temperature coordinate the log conductance is affine with slope `-Eₐ / k_B`.
With known positive `k_B`, two distinct positive temperatures and their conductances determine
the energy. For positive prefactor and scale, its sign determines whether conductance rises,
stays constant, or falls as positive temperature increases. A fixed positive geometric factor
rescales the prefactor. Two channels with positive prefactors, a common positive scale and
distinct energies cannot equal one such channel throughout a positive window of positive length.

## Reference

- L. Sun, C. H. Hendon, M. A. Minier, A. Walsh and M. Dincă, “Million-Fold Electrical
  Conductivity Enhancement in Fe₂(DEBDC) versus Mn₂(DEBDC) (E = S, O)”, *JACS* **137**
  (2015), 6164–6167, Eq. (1) and Table 1. <https://doi.org/10.1021/jacs.5b02897>
-/

@[expose] public section

namespace Domains.Chemistry.Kinetics.ArrheniusConductance

/-- Single-channel conductance `G₀ exp(-Eₐ / (k_B T))`. Its physical use assumes constant
`G₀ > 0`, `k_B > 0` and energy per carrier `Eₐ`, on a stated positive temperature window.
The real-valued definition itself imposes none of these restrictions. -/
noncomputable def arrheniusConductance (G₀ Eₐ k_B T : ℝ) : ℝ :=
  G₀ * Real.exp (-Eₐ / (k_B * T))

/-- A positive prefactor gives positive conductance for every real energy, scale and temperature,
including points outside the physical domain. -/
theorem arrheniusConductance_pos {G₀ : ℝ} (hG₀ : 0 < G₀) (Eₐ k_B T : ℝ) :
    0 < arrheniusConductance G₀ Eₐ k_B T :=
  mul_pos hG₀ (Real.exp_pos _)

private theorem exponent_eq (Eₐ k_B T : ℝ) :
    -Eₐ / (k_B * T) = -(Eₐ / k_B) * (1 / T) := by
  rw [mul_one_div, div_mul_eq_div_div, neg_div k_B Eₐ]

/-- For all real inputs, the conductance formula is the Arrhenius rate formula in activation-
temperature coordinates `B = Eₐ / k_B`. This equates numerical formulas, not physical units. -/
theorem arrheniusConductance_eq_arrheniusRateConstant (G₀ Eₐ k_B T : ℝ) :
    arrheniusConductance G₀ Eₐ k_B T =
      Chemistry.ReactingTransportPorts.arrheniusRateConstant G₀ (Eₐ / k_B) T := by
  rw [arrheniusConductance, Chemistry.ReactingTransportPorts.arrheniusRateConstant,
    exponent_eq, mul_one_div]

/-- For a positive prefactor, the logarithm of the extended conductance is affine in `1 / T`,
with intercept `log G₀` and slope `-(Eₐ / k_B)`, even under total division at zero. -/
theorem log_arrheniusConductance {G₀ : ℝ} (hG₀ : 0 < G₀) (Eₐ k_B T : ℝ) :
    Real.log (arrheniusConductance G₀ Eₐ k_B T) = Real.log G₀ - (Eₐ / k_B) * (1 / T) := by
  rw [arrheniusConductance, Real.log_mul hG₀.ne' (Real.exp_ne_zero _), Real.log_exp,
    exponent_eq, neg_mul, sub_eq_add_neg]

/-- A positive observed conductance agrees with the model with positive prefactor exactly when
its logarithm lies on the line of intercept `log G₀` and slope `-(Eₐ / k_B)` in `1 / T`.
This algebraic equivalence also holds for the all-real extension. -/
theorem eq_arrheniusConductance_iff_log {G G₀ : ℝ} (hG₀ : 0 < G₀) (hG : 0 < G) (Eₐ k_B T : ℝ) :
    G = arrheniusConductance G₀ Eₐ k_B T ↔ Real.log G = Real.log G₀ - (Eₐ / k_B) * (1 / T) := by
  rw [← log_arrheniusConductance hG₀]
  exact (Real.log_injOn_pos.eq_iff hG (arrheniusConductance_pos hG₀ Eₐ k_B T)).symm

/-- For positive `G₀` and `G`, the conductance law is equivalent to the normalized log plot
through the origin with slope `-(Eₐ / k_B)`. This includes all nonzero scales and temperatures,
and remains a formal identity at zero under total division. -/
theorem eq_arrheniusConductance_iff_log_ratio {G G₀ : ℝ} (hG₀ : 0 < G₀) (hG : 0 < G)
    (Eₐ k_B T : ℝ) : G = arrheniusConductance G₀ Eₐ k_B T ↔
      Real.log (G / G₀) = -(Eₐ / k_B) * (1 / T) := by
  rw [eq_arrheniusConductance_iff_log hG₀ hG, Real.log_div hG.ne' hG₀.ne',
    sub_eq_iff_eq_add, neg_mul, add_comm, sub_eq_add_neg]

/-- On a closed window, a sample follows the law with positive prefactor exactly when its
readings there are positive and satisfy `Real.log (G T / G₀) = -(Eₐ / k_B) * (1 / T)`, the
reciprocal-temperature line with zero intercept.
This needs no information outside the window. Algebraically it holds for all real endpoints and
scales; physically one takes `0 < T₁ ≤ T₂` and `k_B > 0`. -/
theorem eqOn_iff_pos_and_log_ratio {G : ℝ → ℝ} {G₀ : ℝ} (hG₀ : 0 < G₀) (Eₐ k_B T₁ T₂ : ℝ) :
    Set.EqOn G (arrheniusConductance G₀ Eₐ k_B) (Set.Icc T₁ T₂) ↔
      ∀ T ∈ Set.Icc T₁ T₂, 0 < G T ∧ Real.log (G T / G₀) = -(Eₐ / k_B) * (1 / T) := by
  constructor
  · intro h T hT
    have hp : 0 < G T := h hT ▸ arrheniusConductance_pos hG₀ Eₐ k_B T
    exact ⟨hp, (eq_arrheniusConductance_iff_log_ratio hG₀ hp Eₐ k_B T).mp (h hT)⟩
  · intro h T hT
    obtain ⟨hp, hl⟩ := h T hT
    exact (eq_arrheniusConductance_iff_log_ratio hG₀ hp Eₐ k_B T).mpr hl

/-- In reciprocal temperature `x`, the log conductance of the all-real extension has derivative
`-(Eₐ / k_B)` at every `x`, provided `G₀ > 0`. No derivative in `T` is asserted. -/
theorem hasDerivAt_log_arrheniusConductance_inv {G₀ : ℝ} (hG₀ : 0 < G₀) (Eₐ k_B x : ℝ) :
    HasDerivAt (fun u ↦ Real.log (arrheniusConductance G₀ Eₐ k_B (1 / u))) (-(Eₐ / k_B)) x := by
  simpa only [log_arrheniusConductance hG₀, one_div_one_div] using
    ((hasDerivAt_const_mul (x := x) (Eₐ / k_B)).const_sub (Real.log G₀))

private theorem one_div_mem_window {T₁ T₂ u : ℝ} (h₂ : 0 < T₂)
    (hu : u ∈ Set.Icc (1 / T₂) (1 / T₁)) : 1 / u ∈ Set.Icc T₁ T₂ := by
  have h : 0 < 1 / T₂ := one_div_pos.mpr h₂
  constructor
  · simpa only [one_div_one_div] using one_div_le_one_div_of_le (h.trans_le hu.1) hu.2
  · simpa only [one_div_one_div] using one_div_le_one_div_of_le h hu.1

/-- If `G` agrees with the model with positive prefactor on `[T₁, T₂]`, `0 < T₁ ≤ T₂`, then
`u ↦ log (G (1 / u))` has derivative `-(Eₐ / k_B)` within `[1 / T₂, 1 / T₁]` at each point
of that interval, including the endpoints. No values outside the fit window are prescribed.
This holds for every real energy and scale; the physical scale is positive. -/
theorem hasDerivWithinAt_log_inv_of_eqOn {G : ℝ → ℝ} {G₀ Eₐ k_B T₁ T₂ x : ℝ}
    (hG₀ : 0 < G₀) (h₁ : 0 < T₁) (h₁₂ : T₁ ≤ T₂)
    (hG : Set.EqOn G (arrheniusConductance G₀ Eₐ k_B) (Set.Icc T₁ T₂))
    (hx : x ∈ Set.Icc (1 / T₂) (1 / T₁)) :
    HasDerivWithinAt (fun u ↦ Real.log (G (1 / u))) (-(Eₐ / k_B))
      (Set.Icc (1 / T₂) (1 / T₁)) x := by
  apply (hasDerivAt_log_arrheniusConductance_inv hG₀ Eₐ k_B x).hasDerivWithinAt.congr_of_mem _ hx
  intro u hu
  exact congrArg Real.log (hG (one_div_mem_window (h₁.trans_le h₁₂) hu))

/-- For positive prefactor and scale, the secant slope of log conductance in inverse temperature,
multiplied by `-k_B`, recovers `Eₐ` from any two distinct positive temperatures, in either order. -/
theorem recover_activationEnergy {G₀ k_B T₁ T₂ : ℝ} (Eₐ : ℝ) (hG₀ : 0 < G₀) (hk : 0 < k_B)
    (h₁ : 0 < T₁) (h₂ : 0 < T₂) (hT : T₁ ≠ T₂) :
    -k_B * (Real.log (arrheniusConductance G₀ Eₐ k_B T₂) -
      Real.log (arrheniusConductance G₀ Eₐ k_B T₁)) / (1 / T₂ - 1 / T₁) = Eₐ := by
  have hd : 1 / T₂ - 1 / T₁ ≠ 0 := sub_ne_zero.mpr fun h ↦
    hT (by simpa using (div_eq_div_iff h₂.ne' h₁.ne').mp h)
  rw [log_arrheniusConductance hG₀, log_arrheniusConductance hG₀, div_eq_iff hd]
  rw [sub_sub_sub_cancel_left, ← mul_sub, neg_mul, ← mul_assoc, mul_div_cancel₀ _ hk.ne',
    ← mul_neg, neg_sub]

private theorem conductance_lt_iff {G₀ : ℝ} (hG₀ : 0 < G₀) (Eₐ k_B x y : ℝ) :
    arrheniusConductance G₀ Eₐ k_B x < arrheniusConductance G₀ Eₐ k_B y ↔
      -(Eₐ / k_B) * (1 / x) < -(Eₐ / k_B) * (1 / y) := by
  simp only [arrheniusConductance, mul_lt_mul_iff_right₀ hG₀, Real.exp_lt_exp, exponent_eq]

/-- For positive `G₀`, `k_B`, and `Eₐ`, conductance is strictly increasing on all positive
temperatures, hence on each positive physical window. -/
theorem arrheniusConductance_strictMonoOn {G₀ Eₐ k_B : ℝ} (hG₀ : 0 < G₀) (hk : 0 < k_B)
    (hE : 0 < Eₐ) : StrictMonoOn (arrheniusConductance G₀ Eₐ k_B) (Set.Ioi 0) := by
  intro x hx y _ hxy
  apply (conductance_lt_iff hG₀ Eₐ k_B x y).mpr
  exact mul_lt_mul_of_neg_left (one_div_lt_one_div_of_lt hx hxy) (neg_neg_of_pos (div_pos hE hk))

/-- At zero activation energy the extended conductance equals the prefactor at every real
temperature, with no sign assumptions on the scale or prefactor. -/
@[simp] theorem arrheniusConductance_zero_energy (G₀ k_B T : ℝ) :
    arrheniusConductance G₀ 0 k_B T = G₀ := by
  simp [arrheniusConductance]

/-- For positive `G₀` and `k_B` but negative `Eₐ`, conductance is strictly decreasing on
positive temperatures, hence on every positive physical window. -/
theorem arrheniusConductance_strictAntiOn {G₀ Eₐ k_B : ℝ} (hG₀ : 0 < G₀) (hk : 0 < k_B)
    (hE : Eₐ < 0) : StrictAntiOn (arrheniusConductance G₀ Eₐ k_B) (Set.Ioi 0) := by
  intro x hx y _ hxy
  apply (conductance_lt_iff hG₀ Eₐ k_B y x).mpr
  exact mul_lt_mul_of_pos_left (one_div_lt_one_div_of_lt hx hxy)
    (neg_pos.mpr (div_neg_of_neg_of_pos hE hk))

/-- If a sample agrees with the law only on `[T₁, T₂]`, where `T₁ > 0`, and its prefactor,
activation energy and scale are positive, its conductance is strictly increasing there.
No condition on the sample outside the window is needed. -/
theorem strictMonoOn_of_eqOn {G : ℝ → ℝ} {G₀ Eₐ k_B T₁ T₂ : ℝ} (hG₀ : 0 < G₀)
    (hE : 0 < Eₐ) (hk : 0 < k_B) (h₁ : 0 < T₁)
    (hG : Set.EqOn G (arrheniusConductance G₀ Eₐ k_B) (Set.Icc T₁ T₂)) :
    StrictMonoOn G (Set.Icc T₁ T₂) := by
  intro x hx y hy hxy
  rw [hG hx, hG hy]
  exact arrheniusConductance_strictMonoOn hG₀ hk hE (h₁.trans_le hx.1) (h₁.trans_le hy.1) hxy

/-- As temperature tends to positive infinity, extended conductance tends to `G₀`, for all real
parameters, including nonzero `k_B`. This limit concerns the formula, not measured data. -/
theorem tendsto_arrheniusConductance (G₀ Eₐ k_B : ℝ) :
    Filter.Tendsto (arrheniusConductance G₀ Eₐ k_B) Filter.atTop (nhds G₀) := by
  have h : Filter.Tendsto (fun T : ℝ ↦ -(Eₐ / k_B) * T⁻¹) Filter.atTop (nhds 0) := by
    simpa using (tendsto_inv_atTop_zero (𝕜 := ℝ)).const_mul (-(Eₐ / k_B))
  change Filter.Tendsto (fun T ↦ G₀ * Real.exp (-Eₐ / (k_B * T))) _ _
  simpa only [Function.comp_def, exponent_eq, one_div, Real.exp_zero, mul_one] using
    (((Real.continuous_exp.tendsto 0).comp h).const_mul G₀)

/-- A fixed geometric factor multiplies the prefactor and leaves the activation energy unchanged.
This identity holds for all real inputs; a positive factor converts positive physical conductance
into positive conductivity when the sample geometry is fixed. -/
theorem scale_arrheniusConductance (c G₀ Eₐ k_B T : ℝ) :
    c * arrheniusConductance G₀ Eₐ k_B T = arrheniusConductance (c * G₀) Eₐ k_B T :=
  (mul_assoc _ _ _).symm

private theorem conductance_shift (A E k x d : ℝ) :
    arrheniusConductance A E k (1 / (x + d)) =
      arrheniusConductance A E k (1 / x) * Real.exp (-(E / k) * d) := by
  simp only [arrheniusConductance, exponent_eq, one_div_one_div, mul_add, Real.exp_add, mul_assoc]

-- At three equally spaced reciprocal temperatures, the conductances of a single channel form a
-- geometric progression. For a positive sum, its middle term squared falls short by `a*b*(p-q)^2`.
private theorem incompatible_progressions {a b c p q r : ℝ} (ha : 0 < a) (hb : 0 < b)
    (hpq : p ≠ q) (h₀ : a + b = c) (h₁ : a * p + b * q = c * r)
    (h₂ : a * p * p + b * q * q = c * r * r) : False := by
  have hz : a * b * (p - q) ^ 2 = 0 := calc
    _ = (a + b) * (a * p * p + b * q * q) - (a * p + b * q) ^ 2 := by ring
    _ = 0 := by rw [h₀, h₁, h₂]; ring
  exact (mul_pos (mul_pos ha hb) (sq_pos_of_ne_zero (sub_ne_zero.mpr hpq))).ne' hz

/-- On any positive window of positive length, two Arrhenius channels with positive prefactors,
common positive `k_B`, and distinct activation energies cannot sum to a single channel with the
same `k_B`, for any proposed prefactor `C` or energy `E`. -/
theorem sum_ne_single_on_window {A B E₁ E₂ k_B T₁ T₂ : ℝ} (hA : 0 < A) (hB : 0 < B)
    (hk : 0 < k_B) (hE : E₁ ≠ E₂) (h₁ : 0 < T₁) (hT : T₁ < T₂) (C E : ℝ) :
    ¬ Set.EqOn (fun T ↦ arrheniusConductance A E₁ k_B T + arrheniusConductance B E₂ k_B T)
      (arrheniusConductance C E k_B) (Set.Icc T₁ T₂) := by
  intro heq
  let x := 1 / T₂
  let d := (1 / T₁ - x) / 2
  have hd : 0 < d := half_pos (sub_pos.mpr (one_div_lt_one_div_of_lt h₁ hT))
  have hend : x + d + d = 1 / T₁ := by dsimp [d]; ring
  have hmem {u : ℝ} (hl : x ≤ u) (hu : u ≤ 1 / T₁) : 1 / u ∈ Set.Icc T₁ T₂ :=
    one_div_mem_window (h₁.trans hT) ⟨hl, hu⟩
  have h₀ := heq (hmem (le_refl x) (by linarith))
  have hₘ := heq (hmem (le_add_of_nonneg_right hd.le) (by linarith : x + d ≤ 1 / T₁))
  have h₂ := heq (hmem (by linarith : x ≤ x + d + d) hend.le)
  have hpq : Real.exp (-(E₁ / k_B) * d) ≠ Real.exp (-(E₂ / k_B) * d) := by
    simpa only [ne_eq, Real.exp_injective.eq_iff, mul_left_inj' hd.ne', neg_inj,
      div_left_inj₀ hk.ne'] using hE
  simp only [conductance_shift] at hₘ h₂
  exact incompatible_progressions (arrheniusConductance_pos hA _ _ _)
    (arrheniusConductance_pos hB _ _ _) hpq h₀ hₘ h₂

end Domains.Chemistry.Kinetics.ArrheniusConductance
