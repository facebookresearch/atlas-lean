/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Analysis.SpecialFunctions.Complex.Arg
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Arctan
public import Mathlib.Analysis.SpecialFunctions.Log.Base
public import MathlibExt.ControlTheory.Signals.FirstOrderFilters

import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FunProp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Frequency response of first-order low-pass and high-pass filters

For a positive real time constant `τ` and angular frequency `ω : ℝ`, the frequency
responses of the first-order low-pass filter `1 / (1 + s * τ)` and its complementary
high-pass filter `s * τ / (1 + s * τ)` are `firstOrderLowPass (ω * τ)` and
`firstOrderHighPass (ω * τ)`. The main result,
`InformationTheory.firstOrderFilterFrequencyResponse`, states their squared gains,
the arctangent formulas for the low-pass phase at every frequency and the high-pass
phase at nonzero frequency (with no phase assigned to its zero response at `ω = 0`),
the half-power corner at `|ω| = 1 / τ` with its signed corner phases, and the decibel
limits and logarithmic asymptotes.

Source: K. J. Åström and R. M. Murray, *Feedback Systems: An Introduction for Scientists
and Engineers*, 2nd ed., Princeton University Press, 2021, electronic edition v3.0i,
§9.6, Figure 9.14a and the following Bode approximations, p. 9-32, treat the low-pass system
`G(s) = a / (s + a)`, `a > 0`. Here `a = 1 / τ`; the statement also treats its complementary
high-pass response. See http://fbsbook.org.
-/

@[expose] public section

open Filter
open scoped Topology

namespace InformationTheory

/-- The norm-squared of the denominator `1 + x * Complex.I` is `1 + x ^ 2`. -/
private theorem denom_normSq (x : ℝ) :
    Complex.normSq (1 + (x : ℂ) * Complex.I) = 1 + x ^ 2 := by
  simpa using Complex.normSq_add_mul_I 1 x

/-- The real part of the low-pass response is `1 / (1 + x ^ 2)`. -/
private theorem lowPass_re (x : ℝ) :
    (MathlibExt.ControlTheory.firstOrderLowPass x).re = 1 / (1 + x ^ 2) := by
  have hre : (1 + (x : ℂ) * Complex.I).re = 1 := by simp
  unfold MathlibExt.ControlTheory.firstOrderLowPass
  rw [one_div, Complex.inv_re, hre, denom_normSq]

/-- The imaginary part of the low-pass response is `-x / (1 + x ^ 2)`. -/
private theorem lowPass_im (x : ℝ) :
    (MathlibExt.ControlTheory.firstOrderLowPass x).im = -x / (1 + x ^ 2) := by
  have him : (1 + (x : ℂ) * Complex.I).im = x := by simp
  unfold MathlibExt.ControlTheory.firstOrderLowPass
  rw [one_div, Complex.inv_im, him, denom_normSq]

/-- The low-pass response is never zero. -/
private theorem lowPass_ne_zero (x : ℝ) :
    MathlibExt.ControlTheory.firstOrderLowPass x ≠ 0 := by
  have hsq := MathlibExt.ControlTheory.firstOrderLowPass_sq_norm x
  have hpos : (0 : ℝ) < 1 / (1 + x ^ 2) := by positivity
  intro h
  rw [h, norm_zero, zero_pow two_ne_zero] at hsq
  linarith

/-- The real part of the high-pass response is `x ^ 2 / (1 + x ^ 2)`. -/
private theorem highPass_re (x : ℝ) :
    (MathlibExt.ControlTheory.firstOrderHighPass x).re = x ^ 2 / (1 + x ^ 2) := by
  have hden : (1 : ℝ) + x ^ 2 ≠ 0 := by positivity
  unfold MathlibExt.ControlTheory.firstOrderHighPass
  rw [Complex.sub_re, Complex.one_re, lowPass_re]
  field_simp
  ring

/-- The imaginary part of the high-pass response is `x / (1 + x ^ 2)`. -/
private theorem highPass_im (x : ℝ) :
    (MathlibExt.ControlTheory.firstOrderHighPass x).im = x / (1 + x ^ 2) := by
  unfold MathlibExt.ControlTheory.firstOrderHighPass
  rw [Complex.sub_im, Complex.one_im, lowPass_im]
  ring

/-- The high-pass response is nonzero at nonzero frequency. -/
private theorem highPass_ne_zero_of_ne {x : ℝ} (hx : x ≠ 0) :
    MathlibExt.ControlTheory.firstOrderHighPass x ≠ 0 := by
  have hsq := MathlibExt.ControlTheory.firstOrderHighPass_sq_norm x
  have hpos : (0 : ℝ) < x ^ 2 / (1 + x ^ 2) := by positivity
  intro h
  rw [h, norm_zero, zero_pow two_ne_zero] at hsq
  linarith

/-- A complex number with positive real part has its argument in `(-π / 2, π / 2)`. -/
private theorem arg_mem_Ioo_of_re_pos {z : ℂ} (hre : 0 < z.re) :
    Complex.arg z ∈ Set.Ioo (-(Real.pi / 2)) (Real.pi / 2) := by
  have h := Complex.abs_arg_lt_pi_div_two_iff.mpr (Or.inl hre)
  rw [abs_lt] at h
  exact Set.mem_Ioo.mpr h

/-- A complex number with positive real part has argument `arctan (im / re)`. -/
private theorem arg_eq_arctan_of_re_pos {z : ℂ} (hre : 0 < z.re) :
    Complex.arg z = Real.arctan (z.im / z.re) :=
  (Real.arctan_eq_of_tan_eq (Complex.tan_arg z) (arg_mem_Ioo_of_re_pos hre)).symm

/-- The low-pass phase is `-arctan x`. -/
private theorem lowPass_arg (x : ℝ) :
    Complex.arg (MathlibExt.ControlTheory.firstOrderLowPass x) = -Real.arctan x := by
  have hre : 0 < (MathlibExt.ControlTheory.firstOrderLowPass x).re := by
    rw [lowPass_re]
    positivity
  rw [arg_eq_arctan_of_re_pos hre, lowPass_im, lowPass_re]
  have hratio : (-x / (1 + x ^ 2)) / (1 / (1 + x ^ 2)) = -x := by
    have hden : (1 : ℝ) + x ^ 2 ≠ 0 := by positivity
    field_simp
  rw [hratio]
  exact Real.arctan_neg x

/-- The high-pass phase at nonzero frequency is `arctan (1 / x)`. -/
private theorem highPass_arg {x : ℝ} (hx : x ≠ 0) :
    Complex.arg (MathlibExt.ControlTheory.firstOrderHighPass x) = Real.arctan (1 / x) := by
  have hre : 0 < (MathlibExt.ControlTheory.firstOrderHighPass x).re := by
    rw [highPass_re]
    positivity
  rw [arg_eq_arctan_of_re_pos hre, highPass_im, highPass_re]
  have hratio : (x / (1 + x ^ 2)) / (x ^ 2 / (1 + x ^ 2)) = 1 / x := by
    have hden : (1 : ℝ) + x ^ 2 ≠ 0 := by positivity
    field_simp
  rw [hratio]

/-- The high-pass phase at `ω * τ`, for `ω ≠ 0` and `τ > 0`. -/
private theorem highPass_arg_form {ω τ : ℝ} (hτ : 0 < τ) (hω : ω ≠ 0) :
    Complex.arg (MathlibExt.ControlTheory.firstOrderHighPass (ω * τ)) =
      Real.arctan (1 / (ω * τ)) :=
  highPass_arg (mul_ne_zero hω (ne_of_gt hτ))

/-- The high-pass phase is positive for positive frequency, for `τ > 0`. -/
private theorem highPass_arg_pos {ω τ : ℝ} (hτ : 0 < τ) (hω : 0 < ω) :
    0 < Complex.arg (MathlibExt.ControlTheory.firstOrderHighPass (ω * τ)) := by
  rw [highPass_arg_form hτ (ne_of_gt hω), Real.arctan_pos]
  positivity

/-- The high-pass phase is negative for negative frequency, for `τ > 0`. -/
private theorem highPass_arg_neg {ω τ : ℝ} (hτ : 0 < τ) (hω : ω < 0) :
    Complex.arg (MathlibExt.ControlTheory.firstOrderHighPass (ω * τ)) < 0 := by
  rw [highPass_arg_form hτ (ne_of_lt hω), Real.arctan_lt_zero]
  exact one_div_neg.mpr (mul_neg_of_neg_of_pos hω hτ)

/-- The high-pass response in `i * ω * τ` form. -/
private theorem highPass_eq_div_form (ω τ : ℝ) :
    MathlibExt.ControlTheory.firstOrderHighPass (ω * τ) =
      (Complex.I * (ω : ℂ) * (τ : ℂ)) /
        (1 + Complex.I * (ω : ℂ) * (τ : ℂ)) := by
  rw [MathlibExt.ControlTheory.firstOrderHighPass_eq_div]
  push_cast
  congr 1 <;> ring

/-- The low-pass squared gain in terms of `ω` and `τ`. -/
private theorem lowPass_sq_norm_form (ω τ : ℝ) :
    ‖MathlibExt.ControlTheory.firstOrderLowPass (ω * τ)‖ ^ 2 =
      1 / (1 + ω ^ 2 * τ ^ 2) := by
  have h := MathlibExt.ControlTheory.firstOrderLowPass_sq_norm (ω * τ)
  have hsq : (ω * τ) ^ 2 = ω ^ 2 * τ ^ 2 := by ring
  rw [h, hsq]

/-- The high-pass squared gain in terms of `ω` and `τ`. -/
private theorem highPass_sq_norm_form (ω τ : ℝ) :
    ‖MathlibExt.ControlTheory.firstOrderHighPass (ω * τ)‖ ^ 2 =
      (ω ^ 2 * τ ^ 2) / (1 + ω ^ 2 * τ ^ 2) := by
  have h := MathlibExt.ControlTheory.firstOrderHighPass_sq_norm (ω * τ)
  have hsq : (ω * τ) ^ 2 = ω ^ 2 * τ ^ 2 := by ring
  rw [h, hsq]

/-- The low-pass squared gain lies in `[0, 1]`. -/
private theorem lowPass_sq_norm_mem_Icc (ω τ : ℝ) :
    ‖MathlibExt.ControlTheory.firstOrderLowPass (ω * τ)‖ ^ 2 ∈ Set.Icc (0 : ℝ) 1 := by
  rw [lowPass_sq_norm_form]
  refine ⟨by positivity, ?_⟩
  rw [div_le_one (by positivity)]
  have hnn : (0 : ℝ) ≤ ω ^ 2 * τ ^ 2 := by positivity
  linarith

/-- The high-pass squared gain lies in `[0, 1]`. -/
private theorem highPass_sq_norm_mem_Icc (ω τ : ℝ) :
    ‖MathlibExt.ControlTheory.firstOrderHighPass (ω * τ)‖ ^ 2 ∈ Set.Icc (0 : ℝ) 1 := by
  rw [highPass_sq_norm_form]
  refine ⟨by positivity, ?_⟩
  rw [div_le_one (by positivity)]
  have hnn : (0 : ℝ) ≤ ω ^ 2 * τ ^ 2 := by positivity
  linarith

/-- The squared gains sum to one. -/
private theorem sq_norm_sum_form (ω τ : ℝ) :
    ‖MathlibExt.ControlTheory.firstOrderLowPass (ω * τ)‖ ^ 2 +
        ‖MathlibExt.ControlTheory.firstOrderHighPass (ω * τ)‖ ^ 2 = 1 :=
  MathlibExt.ControlTheory.firstOrderFilters_sq_norm_sum (ω * τ)

/-- The low-pass phase lies in `(-π / 2, π / 2)`. -/
private theorem lowPass_arg_mem_Ioo (ω τ : ℝ) :
    Complex.arg (MathlibExt.ControlTheory.firstOrderLowPass (ω * τ)) ∈
      Set.Ioo (-(Real.pi / 2)) (Real.pi / 2) := by
  rw [lowPass_arg]
  have h := Real.arctan_mem_Ioo (ω * τ)
  simp only [Set.mem_Ioo] at h ⊢
  constructor <;> linarith [h.1, h.2]

/-- A nonnegative number equals `1 / √2` exactly when its square is `1 / 2`. -/
private theorem norm_eq_inv_sqrt2_iff_sq {a : ℝ} (ha : 0 ≤ a) :
    a = 1 / Real.sqrt 2 ↔ a ^ 2 = 1 / 2 := by
  have h := sq_eq_sq₀ (a := a) (b := 1 / Real.sqrt 2) ha (by positivity)
  have htarget : ((1 : ℝ) / Real.sqrt 2) ^ 2 = 1 / 2 := by
    rw [div_pow, Real.sq_sqrt (by norm_num), one_pow]
  rw [htarget] at h
  exact h.symm

/-- `|ω * τ| = 1` exactly at `|ω| = 1 / τ`, for `τ > 0`. -/
private theorem abs_mul_eq_one_iff {ω τ : ℝ} (hτ : 0 < τ) :
    |ω * τ| = 1 ↔ |ω| = 1 / τ := by
  rw [abs_mul, abs_of_pos hτ]
  exact (eq_div_iff (ne_of_gt hτ)).symm

/-- The low-pass gain is `1 / √2` exactly at `|ω| = 1 / τ`, for `τ > 0`. -/
private theorem lowPass_corner_norm {ω τ : ℝ} (hτ : 0 < τ) :
    ‖MathlibExt.ControlTheory.firstOrderLowPass (ω * τ)‖ = 1 / Real.sqrt 2 ↔
      |ω| = 1 / τ := by
  rw [norm_eq_inv_sqrt2_iff_sq (norm_nonneg _)]
  have hsum := MathlibExt.ControlTheory.firstOrderFilters_sq_norm_sum (ω * τ)
  have hhalf := MathlibExt.ControlTheory.firstOrderFilters_half_power_iff (ω * τ)
  have hsplit : ‖MathlibExt.ControlTheory.firstOrderLowPass (ω * τ)‖ ^ 2 = 1 / 2 ↔
      (‖MathlibExt.ControlTheory.firstOrderLowPass (ω * τ)‖ ^ 2 = 1 / 2 ∧
        ‖MathlibExt.ControlTheory.firstOrderHighPass (ω * τ)‖ ^ 2 = 1 / 2) := by
    refine ⟨fun hlow => ⟨hlow, by linarith⟩, fun h => h.1⟩
  rw [hsplit, hhalf]
  exact abs_mul_eq_one_iff hτ

/-- The high-pass gain is `1 / √2` exactly at `|ω| = 1 / τ`, for `τ > 0`. -/
private theorem highPass_corner_norm {ω τ : ℝ} (hτ : 0 < τ) :
    ‖MathlibExt.ControlTheory.firstOrderHighPass (ω * τ)‖ = 1 / Real.sqrt 2 ↔
      |ω| = 1 / τ := by
  rw [norm_eq_inv_sqrt2_iff_sq (norm_nonneg _)]
  have hsum := MathlibExt.ControlTheory.firstOrderFilters_sq_norm_sum (ω * τ)
  have hhalf := MathlibExt.ControlTheory.firstOrderFilters_half_power_iff (ω * τ)
  have hsplit : ‖MathlibExt.ControlTheory.firstOrderHighPass (ω * τ)‖ ^ 2 = 1 / 2 ↔
      (‖MathlibExt.ControlTheory.firstOrderLowPass (ω * τ)‖ ^ 2 = 1 / 2 ∧
        ‖MathlibExt.ControlTheory.firstOrderHighPass (ω * τ)‖ ^ 2 = 1 / 2) := by
    refine ⟨fun hhigh => ⟨by linarith, hhigh⟩, fun h => h.2⟩
  rw [hsplit, hhalf]
  exact abs_mul_eq_one_iff hτ

/-- The low-pass decibel response in logarithmic form. -/
private theorem db_lowPass_form (ω τ : ℝ) :
    20 * Real.logb 10 ‖MathlibExt.ControlTheory.firstOrderLowPass (ω * τ)‖ =
      -10 * Real.logb 10 (1 + ω ^ 2 * τ ^ 2) := by
  have hsq := lowPass_sq_norm_form ω τ
  have h2 := Real.logb_pow 10 ‖MathlibExt.ControlTheory.firstOrderLowPass (ω * τ)‖ 2
  norm_num at h2
  have hdiv : Real.logb 10 (1 / (1 + ω ^ 2 * τ ^ 2)) =
      -Real.logb 10 (1 + ω ^ 2 * τ ^ 2) := by
    rw [Real.logb_div (by norm_num) (by positivity), Real.logb_one, zero_sub]
  calc 20 * Real.logb 10 ‖MathlibExt.ControlTheory.firstOrderLowPass (ω * τ)‖
      = 10 * (2 * Real.logb 10 ‖MathlibExt.ControlTheory.firstOrderLowPass (ω * τ)‖) := by
        ring
    _ = 10 * Real.logb 10 (‖MathlibExt.ControlTheory.firstOrderLowPass (ω * τ)‖ ^ 2) := by
        rw [← h2]
    _ = 10 * Real.logb 10 (1 / (1 + ω ^ 2 * τ ^ 2)) := by rw [hsq]
    _ = 10 * (-Real.logb 10 (1 + ω ^ 2 * τ ^ 2)) := by rw [hdiv]
    _ = -10 * Real.logb 10 (1 + ω ^ 2 * τ ^ 2) := by ring

/-- The high-pass decibel response in logarithmic form. -/
private theorem db_highPass_form (ω τ : ℝ) :
    20 * Real.logb 10 ‖MathlibExt.ControlTheory.firstOrderHighPass (ω * τ)‖ =
      10 * Real.logb 10 (ω ^ 2 * τ ^ 2 / (1 + ω ^ 2 * τ ^ 2)) := by
  have hsq := highPass_sq_norm_form ω τ
  have h2 :=
    Real.logb_pow 10 ‖MathlibExt.ControlTheory.firstOrderHighPass (ω * τ)‖ 2
  norm_num at h2
  calc 20 * Real.logb 10 ‖MathlibExt.ControlTheory.firstOrderHighPass (ω * τ)‖
      = 10 * (2 * Real.logb 10 ‖MathlibExt.ControlTheory.firstOrderHighPass (ω * τ)‖) := by
        ring
    _ = 10 * Real.logb 10 (‖MathlibExt.ControlTheory.firstOrderHighPass (ω * τ)‖ ^ 2) := by
        rw [← h2]
    _ = 10 * Real.logb 10 (ω ^ 2 * τ ^ 2 / (1 + ω ^ 2 * τ ^ 2)) := by rw [hsq]

/-- The high-pass response vanishes at zero frequency. -/
private theorem highPass_zero (τ : ℝ) :
    MathlibExt.ControlTheory.firstOrderHighPass (0 * τ) = 0 := by
  unfold MathlibExt.ControlTheory.firstOrderHighPass
    MathlibExt.ControlTheory.firstOrderLowPass
  simp

/-- `ω ^ 2 * τ ^ 2` tends to zero with `ω`. -/
private theorem tendsto_sq_mul_sq_nhds (τ : ℝ) :
    Filter.Tendsto (fun ω : ℝ => ω ^ 2 * τ ^ 2) (𝓝 0) (𝓝 0) := by
  have hcont : Continuous (fun ω : ℝ => ω ^ 2 * τ ^ 2) := by fun_prop
  have h0 : (0 : ℝ) ^ 2 * τ ^ 2 = 0 := by norm_num
  have h := hcont.tendsto (0 : ℝ)
  rwa [h0] at h

/-- `ω ^ 2 * τ ^ 2` tends to infinity with `|ω|`, for `τ > 0`. -/
private theorem tendsto_sq_mul_sq_atTop (τ : ℝ) (hτ : 0 < τ) :
    Filter.Tendsto (fun ω : ℝ => ω ^ 2 * τ ^ 2)
      (Filter.comap (fun ω : ℝ => |ω|) Filter.atTop) Filter.atTop := by
  have h1 : Filter.Tendsto (fun ω : ℝ => |ω|)
      (Filter.comap (fun ω : ℝ => |ω|) Filter.atTop) Filter.atTop :=
    Filter.map_comap_le
  have h2 : Filter.Tendsto (fun ω : ℝ => |ω| * τ) _ Filter.atTop :=
    Filter.Tendsto.atTop_mul_const hτ h1
  have h3 : Filter.Tendsto (fun ω : ℝ => (|ω| * τ) ^ 2) _ Filter.atTop :=
    (tendsto_pow_atTop two_ne_zero).comp h2
  exact h3.congr (fun ω => by rw [mul_pow, sq_abs])

/-- The low-pass squared gain tends to one at zero frequency. -/
private theorem tendsto_lowSq_nhds (τ : ℝ) :
    Filter.Tendsto (fun ω : ℝ => (1 : ℝ) / (1 + ω ^ 2 * τ ^ 2)) (𝓝 0) (𝓝 1) := by
  have hs := tendsto_sq_mul_sq_nhds τ
  have hg : ContinuousAt (fun u : ℝ => (1 : ℝ) / (1 + u)) 0 :=
    continuousAt_const.div₀ (continuousAt_const.add continuousAt_id) (by norm_num)
  have h : Filter.Tendsto (fun ω : ℝ => (1 : ℝ) / (1 + ω ^ 2 * τ ^ 2)) (𝓝 0)
      (𝓝 ((fun u : ℝ => (1 : ℝ) / (1 + u)) 0)) :=
    hg.tendsto.comp hs
  have hg0 : (fun u : ℝ => (1 : ℝ) / (1 + u)) 0 = 1 := by norm_num
  rwa [hg0] at h

/-- The low-pass squared gain tends to zero as `|ω| → ∞`, for `τ > 0`. -/
private theorem tendsto_lowSq_atTop (τ : ℝ) (hτ : 0 < τ) :
    Filter.Tendsto (fun ω : ℝ => (1 : ℝ) / (1 + ω ^ 2 * τ ^ 2))
      (Filter.comap (fun ω : ℝ => |ω|) Filter.atTop) (𝓝 0) := by
  have hs := tendsto_sq_mul_sq_atTop τ hτ
  have h1 : Filter.Tendsto (fun ω : ℝ => 1 + ω ^ 2 * τ ^ 2) _ Filter.atTop :=
    tendsto_atTop_add_const_left _ 1 hs
  have h2 : Filter.Tendsto (fun ω : ℝ => (1 + ω ^ 2 * τ ^ 2)⁻¹) _ (𝓝 0) :=
    h1.inv_tendsto_atTop
  exact h2.congr (fun ω => (one_div _).symm)

/-- The high-pass squared gain tends to zero at zero frequency. -/
private theorem tendsto_highSq_nhds (τ : ℝ) :
    Filter.Tendsto (fun ω : ℝ => ω ^ 2 * τ ^ 2 / (1 + ω ^ 2 * τ ^ 2)) (𝓝 0) (𝓝 0) := by
  have h := tendsto_lowSq_nhds τ
  have h1 : Filter.Tendsto (fun ω : ℝ => 1 - 1 / (1 + ω ^ 2 * τ ^ 2)) (𝓝 0) (𝓝 (1 - 1)) :=
    tendsto_const_nhds.sub h
  have heq : (fun ω : ℝ => (1 : ℝ) - 1 / (1 + ω ^ 2 * τ ^ 2)) =
      fun ω : ℝ => ω ^ 2 * τ ^ 2 / (1 + ω ^ 2 * τ ^ 2) := by
    funext ω
    have hden : (1 : ℝ) + ω ^ 2 * τ ^ 2 ≠ 0 := by positivity
    field_simp
    ring
  rw [heq] at h1
  simpa using h1

/-- The high-pass squared gain tends to one as `|ω| → ∞`, for `τ > 0`. -/
private theorem tendsto_highSq_atTop (τ : ℝ) (hτ : 0 < τ) :
    Filter.Tendsto (fun ω : ℝ => ω ^ 2 * τ ^ 2 / (1 + ω ^ 2 * τ ^ 2))
      (Filter.comap (fun ω : ℝ => |ω|) Filter.atTop) (𝓝 1) := by
  have h := tendsto_lowSq_atTop τ hτ
  have h1 : Filter.Tendsto (fun ω : ℝ => 1 - 1 / (1 + ω ^ 2 * τ ^ 2)) _ (𝓝 (1 - 0)) :=
    tendsto_const_nhds.sub h
  have heq : (fun ω : ℝ => (1 : ℝ) - 1 / (1 + ω ^ 2 * τ ^ 2)) =
      fun ω : ℝ => ω ^ 2 * τ ^ 2 / (1 + ω ^ 2 * τ ^ 2) := by
    funext ω
    have hden : (1 : ℝ) + ω ^ 2 * τ ^ 2 ≠ 0 := by positivity
    field_simp
    ring
  rw [heq] at h1
  simpa using h1

/-- The low-pass gain tends to one at zero frequency. -/
private theorem tendsto_normLow_nhds (τ : ℝ) :
    Filter.Tendsto (fun ω : ℝ => ‖MathlibExt.ControlTheory.firstOrderLowPass (ω * τ)‖)
      (𝓝 0) (𝓝 1) := by
  have h := (tendsto_lowSq_nhds τ).sqrt
  rw [Real.sqrt_one] at h
  exact h.congr (fun ω => by
    rw [← lowPass_sq_norm_form ω τ]
    exact Real.sqrt_sq (norm_nonneg _))

/-- The high-pass gain tends to zero at zero frequency. -/
private theorem tendsto_normHigh_nhds (τ : ℝ) :
    Filter.Tendsto (fun ω : ℝ => ‖MathlibExt.ControlTheory.firstOrderHighPass (ω * τ)‖)
      (𝓝 0) (𝓝 0) := by
  have h := (tendsto_highSq_nhds τ).sqrt
  rw [Real.sqrt_zero] at h
  exact h.congr (fun ω => by
    rw [← highPass_sq_norm_form ω τ]
    exact Real.sqrt_sq (norm_nonneg _))

/-- The low-pass gain tends to zero as `|ω| → ∞`, for `τ > 0`. -/
private theorem tendsto_normLow_atTop (τ : ℝ) (hτ : 0 < τ) :
    Filter.Tendsto (fun ω : ℝ => ‖MathlibExt.ControlTheory.firstOrderLowPass (ω * τ)‖)
      (Filter.comap (fun ω : ℝ => |ω|) Filter.atTop) (𝓝 0) := by
  have h := (tendsto_lowSq_atTop τ hτ).sqrt
  rw [Real.sqrt_zero] at h
  exact h.congr (fun ω => by
    rw [← lowPass_sq_norm_form ω τ]
    exact Real.sqrt_sq (norm_nonneg _))

/-- The high-pass gain tends to one as `|ω| → ∞`, for `τ > 0`. -/
private theorem tendsto_normHigh_atTop (τ : ℝ) (hτ : 0 < τ) :
    Filter.Tendsto (fun ω : ℝ => ‖MathlibExt.ControlTheory.firstOrderHighPass (ω * τ)‖)
      (Filter.comap (fun ω : ℝ => |ω|) Filter.atTop) (𝓝 1) := by
  have h := (tendsto_highSq_atTop τ hτ).sqrt
  rw [Real.sqrt_one] at h
  exact h.congr (fun ω => by
    rw [← highPass_sq_norm_form ω τ]
    exact Real.sqrt_sq (norm_nonneg _))

/-- `logb 10` of a function tending to one tends to zero. -/
private theorem tendsto_logb10_nhds_one {f : ℝ → ℝ} {l : Filter ℝ}
    (hf : Filter.Tendsto f l (𝓝 1)) :
    Filter.Tendsto (fun x => Real.logb 10 (f x)) l (𝓝 0) := by
  have hlog : Filter.Tendsto (fun x => Real.log (f x)) l (𝓝 (Real.log 1)) :=
    (Real.continuousAt_log one_ne_zero).tendsto.comp hf
  rw [Real.log_one] at hlog
  have h2 := hlog.div_const (Real.log 10)
  rw [zero_div] at h2
  exact h2

/-- The low-pass decibel response tends to zero at zero frequency. -/
private theorem tendsto_dbLow_nhds (τ : ℝ) :
    Filter.Tendsto
      (fun ω : ℝ => 20 * Real.logb 10 ‖MathlibExt.ControlTheory.firstOrderLowPass (ω * τ)‖)
      (𝓝 0) (𝓝 0) := by
  have hs : Filter.Tendsto (fun ω : ℝ => (1 : ℝ) + ω ^ 2 * τ ^ 2) (𝓝 0) (𝓝 1) := by
    have h := tendsto_sq_mul_sq_nhds τ
    have h1 : Filter.Tendsto (fun ω : ℝ => 1 + ω ^ 2 * τ ^ 2) (𝓝 0) (𝓝 (1 + 0)) :=
      tendsto_const_nhds.add h
    simpa using h1
  have hlog := tendsto_logb10_nhds_one hs
  have h3 := hlog.const_mul (-10)
  have h4 : Filter.Tendsto (fun ω : ℝ => -10 * Real.logb 10 (1 + ω ^ 2 * τ ^ 2))
      (𝓝 0) (𝓝 0) := by
    simpa using h3
  exact h4.congr (fun ω => (db_lowPass_form ω τ).symm)

/-- The high-pass decibel response tends to zero as `|ω| → ∞`, for `τ > 0`. -/
private theorem tendsto_dbHigh_atTop (τ : ℝ) (hτ : 0 < τ) :
    Filter.Tendsto
      (fun ω : ℝ => 20 * Real.logb 10 ‖MathlibExt.ControlTheory.firstOrderHighPass (ω * τ)‖)
      (Filter.comap (fun ω : ℝ => |ω|) Filter.atTop) (𝓝 0) := by
  have hn := tendsto_normHigh_atTop τ hτ
  have hlog := tendsto_logb10_nhds_one hn
  have h3 := hlog.const_mul 20
  simpa using h3

/-- The low-pass asymptote: `db` differs from `-20 * logb (|ω| * τ)` by a term
tending to zero as `|ω| → ∞`, for `τ > 0`. -/
private theorem tendsto_dbLow_asymptote_atTop (τ : ℝ) (hτ : 0 < τ) :
    Filter.Tendsto
      (fun ω : ℝ => 20 * Real.logb 10 ‖MathlibExt.ControlTheory.firstOrderLowPass (ω * τ)‖ -
        (-20 * Real.logb 10 (|ω| * τ)))
      (Filter.comap (fun ω : ℝ => |ω|) Filter.atTop) (𝓝 0) := by
  have h1 : Filter.Tendsto (fun ω : ℝ => |ω|)
      (Filter.comap (fun ω : ℝ => |ω|) Filter.atTop) Filter.atTop :=
    Filter.map_comap_le
  have hpos : ∀ᶠ ω in Filter.comap (fun ω : ℝ => |ω|) Filter.atTop, (0 : ℝ) < |ω| :=
    h1.eventually (eventually_gt_atTop 0)
  have hlim : Filter.Tendsto (fun ω : ℝ => 10 * Real.logb 10 (ω ^ 2 * τ ^ 2 / (1 + ω ^ 2 * τ ^ 2)))
      (Filter.comap (fun ω : ℝ => |ω|) Filter.atTop) (𝓝 0) := by
    have hh := tendsto_highSq_atTop τ hτ
    have hlog := tendsto_logb10_nhds_one hh
    have h3 := hlog.const_mul 10
    simpa using h3
  have hev : (fun ω : ℝ => 10 * Real.logb 10 (ω ^ 2 * τ ^ 2 / (1 + ω ^ 2 * τ ^ 2))) =ᶠ[
      Filter.comap (fun ω : ℝ => |ω|) Filter.atTop]
      (fun ω : ℝ => 20 * Real.logb 10 ‖MathlibExt.ControlTheory.firstOrderLowPass (ω * τ)‖ -
        (-20 * Real.logb 10 (|ω| * τ))) := by
    filter_upwards [hpos] with ω hω
    have hu : (0 : ℝ) < |ω| * τ := mul_pos hω hτ
    have hsu : ω ^ 2 * τ ^ 2 = (|ω| * τ) ^ 2 := by rw [mul_pow, sq_abs]
    have hspos : (0 : ℝ) < ω ^ 2 * τ ^ 2 := by
      rw [hsu]
      positivity
    have hs0 : ω ^ 2 * τ ^ 2 ≠ 0 := ne_of_gt hspos
    have hden0 : (1 : ℝ) + ω ^ 2 * τ ^ 2 ≠ 0 := by positivity
    have h2u := Real.logb_pow 10 (|ω| * τ) 2
    norm_num at h2u
    have hsu2 : Real.logb 10 (ω ^ 2 * τ ^ 2) = 2 * Real.logb 10 (|ω| * τ) := by
      rw [hsu]
      exact h2u
    have hdb := db_lowPass_form ω τ
    rw [Real.logb_div hs0 hden0, hsu2, hdb]
    ring
  exact hlim.congr' hev

/-- The high-pass asymptote: `db` differs from `20 * logb (|ω| * τ)` by a term
tending to zero as `ω → 0` in a punctured neighborhood, for `τ > 0`. -/
private theorem tendsto_dbHigh_asymptote_nhds (τ : ℝ) (hτ : 0 < τ) :
    Filter.Tendsto
      (fun ω : ℝ => 20 * Real.logb 10 ‖MathlibExt.ControlTheory.firstOrderHighPass (ω * τ)‖ -
        20 * Real.logb 10 (|ω| * τ))
      (𝓝[≠] (0 : ℝ)) (𝓝 0) := by
  have hlim : Filter.Tendsto (fun ω : ℝ => -10 * Real.logb 10 (1 + ω ^ 2 * τ ^ 2))
      (𝓝[≠] (0 : ℝ)) (𝓝 0) := by
    have h0 : Filter.Tendsto (fun ω : ℝ => -10 * Real.logb 10 (1 + ω ^ 2 * τ ^ 2))
        (𝓝 0) (𝓝 0) := by
      have hs : Filter.Tendsto (fun ω : ℝ => (1 : ℝ) + ω ^ 2 * τ ^ 2) (𝓝 0) (𝓝 1) := by
        have h := tendsto_sq_mul_sq_nhds τ
        have h1 : Filter.Tendsto (fun ω : ℝ => 1 + ω ^ 2 * τ ^ 2) (𝓝 0) (𝓝 (1 + 0)) :=
          tendsto_const_nhds.add h
        simpa using h1
      have hlog := tendsto_logb10_nhds_one hs
      have h3 := hlog.const_mul (-10)
      simpa using h3
    exact h0.mono_left nhdsWithin_le_nhds
  have hev : (fun ω : ℝ => -10 * Real.logb 10 (1 + ω ^ 2 * τ ^ 2)) =ᶠ[𝓝[≠] (0 : ℝ)]
      (fun ω : ℝ => 20 * Real.logb 10 ‖MathlibExt.ControlTheory.firstOrderHighPass (ω * τ)‖ -
        20 * Real.logb 10 (|ω| * τ)) := by
    filter_upwards [self_mem_nhdsWithin] with ω hω
    have hω' : ω ≠ 0 := hω
    have hu : (0 : ℝ) < |ω| * τ := mul_pos (abs_pos.mpr hω') hτ
    have hsu : ω ^ 2 * τ ^ 2 = (|ω| * τ) ^ 2 := by rw [mul_pow, sq_abs]
    have hspos : (0 : ℝ) < ω ^ 2 * τ ^ 2 := by
      rw [hsu]
      positivity
    have hs0 : ω ^ 2 * τ ^ 2 ≠ 0 := ne_of_gt hspos
    have hden0 : (1 : ℝ) + ω ^ 2 * τ ^ 2 ≠ 0 := by positivity
    have h2u := Real.logb_pow 10 (|ω| * τ) 2
    norm_num at h2u
    have hsu2 : Real.logb 10 (ω ^ 2 * τ ^ 2) = 2 * Real.logb 10 (|ω| * τ) := by
      rw [hsu]
      exact h2u
    have hdb := db_highPass_form ω τ
    rw [hdb, Real.logb_div hs0 hden0, hsu2]
    ring
  exact hlim.congr' hev

/-- Frequency response of the first-order low-pass filter `1 / (1 + sτ)` and its
complementary high-pass filter `sτ / (1 + sτ)`, for a positive real time constant `τ`, given by
`firstOrderLowPass (ω * τ)` and `firstOrderHighPass (ω * τ)`.
Their squared gains are complementary, their phases have the stated arctangent formulas,
and each gain is `1 / √2` exactly at `|ω| = 1 / τ`, with the signed corner phases.
The decibel responses have the stated limits and logarithmic asymptotes, whose slopes
are respectively `-20` and `20` decibels per decade.

Here `atAbsInfinity` means `|ω| → ∞`. The optional `phase` assigns no phase to a zero
response. High-pass decibels near zero use a punctured neighborhood, since decibels
are physically defined only for nonzero gain.

Source: K. J. Åström and R. M. Murray, *Feedback Systems: An Introduction for Scientists
and Engineers*, 2nd ed., Princeton University Press, 2021, electronic edition v3.0i,
§9.6, Figure 9.14a and the following Bode approximations, p. 9-32, treat the low-pass system
`G(s) = a / (s + a)`, `a > 0`. Here `a = 1 / τ`; the statement also treats its complementary
high-pass response. See http://fbsbook.org. -/
theorem firstOrderFilterFrequencyResponse (τ : ℝ) (hτ : 0 < τ) :
    let H_L : ℝ → ℂ := fun ω => MathlibExt.ControlTheory.firstOrderLowPass (ω * τ)
    let H_H : ℝ → ℂ := fun ω => MathlibExt.ControlTheory.firstOrderHighPass (ω * τ)
    let phase : ℂ → Option ℝ := fun z => if z = 0 then none else some (Complex.arg z)
    let db : ℂ → ℝ := fun z => 20 * Real.logb 10 ‖z‖
    let atAbsInfinity : Filter ℝ := comap (fun ω : ℝ => |ω|) atTop
    (∀ ω : ℝ,
      H_H ω = (Complex.I * (ω : ℂ) * (τ : ℂ)) /
        (1 + Complex.I * (ω : ℂ) * (τ : ℂ)) ∧
      ‖H_L ω‖ ^ 2 = 1 / (1 + ω ^ 2 * τ ^ 2) ∧
      ‖H_H ω‖ ^ 2 = (ω ^ 2 * τ ^ 2) / (1 + ω ^ 2 * τ ^ 2) ∧
      ‖H_L ω‖ ^ 2 ∈ Set.Icc (0 : ℝ) 1 ∧
      ‖H_H ω‖ ^ 2 ∈ Set.Icc (0 : ℝ) 1 ∧
      ‖H_L ω‖ ^ 2 + ‖H_H ω‖ ^ 2 = 1 ∧
      Complex.arg (H_L ω) = -Real.arctan (ω * τ) ∧
      Complex.arg (H_L ω) ∈ Set.Ioo (-(Real.pi / 2)) (Real.pi / 2) ∧
      phase (H_L ω) = some (-Real.arctan (ω * τ)) ∧
      (ω ≠ 0 → Complex.arg (H_H ω) = Real.arctan (1 / (ω * τ)) ∧
        phase (H_H ω) = some (Real.arctan (1 / (ω * τ)))) ∧
      (0 < ω → 0 < Complex.arg (H_H ω)) ∧
      (ω < 0 → Complex.arg (H_H ω) < 0) ∧
      (‖H_L ω‖ = 1 / Real.sqrt 2 ↔ |ω| = 1 / τ) ∧
      (‖H_H ω‖ = 1 / Real.sqrt 2 ↔ |ω| = 1 / τ) ∧
      db (H_L ω) = -10 * Real.logb 10 (1 + ω ^ 2 * τ ^ 2)) ∧
    Tendsto (fun ω => ‖H_L ω‖) (𝓝 (0 : ℝ)) (𝓝 1) ∧
    Tendsto (fun ω => ‖H_H ω‖) (𝓝 (0 : ℝ)) (𝓝 0) ∧
    Tendsto (fun ω => ‖H_L ω‖) atAbsInfinity (𝓝 0) ∧
    Tendsto (fun ω => ‖H_H ω‖) atAbsInfinity (𝓝 1) ∧
    H_H 0 = 0 ∧
    phase (H_H 0) = none ∧
    Complex.arg (H_L (1 / τ)) = -(Real.pi / 4) ∧
    Complex.arg (H_H (1 / τ)) = Real.pi / 4 ∧
    Complex.arg (H_L (-(1 / τ))) = Real.pi / 4 ∧
    Complex.arg (H_H (-(1 / τ))) = -(Real.pi / 4) ∧
    Tendsto (fun ω => db (H_L ω)) (𝓝 (0 : ℝ)) (𝓝 0) ∧
    Tendsto (fun ω => db (H_L ω) - (-20 * Real.logb 10 (|ω| * τ)))
      atAbsInfinity (𝓝 0) ∧
    Tendsto (fun ω => db (H_H ω) - 20 * Real.logb 10 (|ω| * τ))
      (𝓝[≠] (0 : ℝ)) (𝓝 0) ∧
    Tendsto (fun ω => db (H_H ω)) atAbsInfinity (𝓝 0)
    := by
  intro H_L H_H phase db atAbsInfinity
  refine ⟨fun ω => ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · exact highPass_eq_div_form ω τ
    · exact lowPass_sq_norm_form ω τ
    · exact highPass_sq_norm_form ω τ
    · exact lowPass_sq_norm_mem_Icc ω τ
    · exact highPass_sq_norm_mem_Icc ω τ
    · exact sq_norm_sum_form ω τ
    · exact lowPass_arg (ω * τ)
    · exact lowPass_arg_mem_Ioo ω τ
    · have hne : H_L ω ≠ 0 := lowPass_ne_zero (ω * τ)
      have harg : Complex.arg (H_L ω) = -Real.arctan (ω * τ) := lowPass_arg (ω * τ)
      change (if H_L ω = 0 then (none : Option ℝ) else some (Complex.arg (H_L ω))) =
        some (-Real.arctan (ω * τ))
      rw [ite_eq_right hne, harg]
    · intro hω
      have harg : Complex.arg (H_H ω) = Real.arctan (1 / (ω * τ)) :=
        highPass_arg_form hτ hω
      have hne : H_H ω ≠ 0 :=
        highPass_ne_zero_of_ne (mul_ne_zero hω (ne_of_gt hτ))
      refine ⟨harg, ?_⟩
      change (if H_H ω = 0 then (none : Option ℝ) else some (Complex.arg (H_H ω))) =
        some (Real.arctan (1 / (ω * τ)))
      rw [ite_eq_right hne, harg]
    · exact highPass_arg_pos hτ
    · exact highPass_arg_neg hτ
    · exact lowPass_corner_norm hτ
    · exact highPass_corner_norm hτ
    · exact db_lowPass_form ω τ
  · exact tendsto_normLow_nhds τ
  · exact tendsto_normHigh_nhds τ
  · exact tendsto_normLow_atTop τ hτ
  · exact tendsto_normHigh_atTop τ hτ
  · exact highPass_zero τ
  · have h0 : H_H 0 = 0 := highPass_zero τ
    change (if H_H 0 = 0 then (none : Option ℝ) else some (Complex.arg (H_H 0))) = none
    rw [ite_eq_left h0]
  · have h1 : (1 / τ) * τ = 1 := one_div_mul_cancel (ne_of_gt hτ)
    change Complex.arg (MathlibExt.ControlTheory.firstOrderLowPass ((1 / τ) * τ)) =
      -(Real.pi / 4)
    rw [h1, lowPass_arg, Real.arctan_one]
  · have h1 : (1 / τ) * τ = 1 := one_div_mul_cancel (ne_of_gt hτ)
    change Complex.arg (MathlibExt.ControlTheory.firstOrderHighPass ((1 / τ) * τ)) =
      Real.pi / 4
    rw [h1, highPass_arg (x := (1 : ℝ)) one_ne_zero, div_one, Real.arctan_one]
  · have h1 : (-(1 / τ)) * τ = -1 := by
      rw [neg_mul, one_div_mul_cancel (ne_of_gt hτ)]
    change Complex.arg (MathlibExt.ControlTheory.firstOrderLowPass ((-(1 / τ)) * τ)) =
      Real.pi / 4
    rw [h1, lowPass_arg, Real.arctan_neg, Real.arctan_one]
    ring
  · have h1 : (-(1 / τ)) * τ = -1 := by
      rw [neg_mul, one_div_mul_cancel (ne_of_gt hτ)]
    change Complex.arg (MathlibExt.ControlTheory.firstOrderHighPass ((-(1 / τ)) * τ)) =
      -(Real.pi / 4)
    rw [h1, highPass_arg (x := (-1 : ℝ)) (by norm_num)]
    have h2 : (1 : ℝ) / (-1) = -1 := by norm_num
    rw [h2, Real.arctan_neg, Real.arctan_one]
  · exact tendsto_dbLow_nhds τ
  · exact tendsto_dbLow_asymptote_atTop τ hτ
  · exact tendsto_dbHigh_asymptote_nhds τ hτ
  · exact tendsto_dbHigh_atTop τ hτ

end InformationTheory
