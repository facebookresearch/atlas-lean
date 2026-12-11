/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Angle
import Mathlib.MeasureTheory.Function.Floor
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Periodic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Output of a switching phase-sensitive detector

The response of a square-wave (lock-in) detector to sinusoids, harmonics and constants, its
quadrature channel, and the response to a sinusoidal reference.

## i. Overview

For `ω > 0` and `T = 2π / ω`, the square wave `s` is `1` when the fractional part of `t / T`
is below `1 / 2` and `-1` otherwise, so it is `1` on `[k T, k T + T / 2)` and `-1` on
`[k T + T / 2, (k + 1) T)` for every integer `k`. Averaging the product of a reference `r` and
an input `V` over `N ≥ 1` whole periods, `D_r[V] = (1 / (N T)) ∫₀^{N T} r V`, the switching
detector `D = D_s` turns `V₀ sin (ω t + φ)` into `(2 V₀ / π) cos φ`, weights the harmonic
`V_m sin (m ω t + ψ)` (`m ≥ 1`) by `(1 - (-1) ^ m) / (m π)`, and rejects constants. It is linear
on inputs integrable over `[0, N T]`. The quadrature reference `s (t + T / 4)` gives
`(2 V₀ / π) sin φ`, and the two outputs determine a positive amplitude and its phase modulo
`2π`. The reference `2 sin (ω t)` gives `V₀ cos φ` and rejects every harmonic `m ≠ 1`.

The integrands are `T`-periodic, so the average over `N` periods is the average over one. On one
period the square wave is `1` on `(0, T / 2)` and `-1` on `(T / 2, T)`, and the integral of
`sin (m ω t + ψ)` over each half is explicit. The quadrature channel is a shift of the input by
a quarter period. The sinusoidal reference uses the product-to-sum identity
`2 sin a sin b = cos (a - b) - cos (a + b)` and the vanishing of the integral of
`cos (j ω t + ψ)` over whole periods for every nonzero integer `j`.

## ii. Key results

- `switchingDetector_output`: the square wave on its intervals, the outputs for a sinusoid, a
  harmonic and a constant, linearity, the quadrature channel, the determination of amplitude
  and phase, and the sinusoidal reference.

## iii. Table of contents

- A. The square wave
- B. Averages against the square wave
- C. The quadrature channel and the amplitude and phase
- D. The sinusoidal reference
- E. The output theorem

## iv. References

- J. Stoltenberg and O. E. Vilches, *Appendix D: The Phase Sensitive (Lock-In) Detector*,
  Physics 111B Experimentation Lab, University of California, Berkeley (1995, revised 1997),
  https://experimentationlab.berkeley.edu/appendices/LLS-Appendix-D-the-Phase-Sensitive-Lock-In-Detector/.
  It gives the switching detector and its output `(2 V₀ / π) cos φ`, averaged over one
  reference period; the other results are derived here.
-/

@[expose] public section

namespace PhyslibExt.Instrumentation.SwitchingPhaseSensitiveDetector

open Real MeasureTheory Set intervalIntegral

/-! ## A. The square wave -/

/-- The square wave of period `T`: `1` when the fractional part of `t / T` is below `1 / 2`,
and `-1` otherwise. -/
private noncomputable def sw (T t : ℝ) : ℝ := if Int.fract (t / T) < 1 / 2 then 1 else -1

private lemma fract_eq_of_mem {T t : ℝ} (hT : 0 < T) {k : ℤ} (h₁ : k * T ≤ t)
    (h₂ : t < (k + 1) * T) : Int.fract (t / T) = t / T - k := by
  rw [Int.fract_eq_iff]
  refine ⟨?_, ?_, k, by ring⟩
  · rw [sub_nonneg, le_div_iff₀ hT]
    exact h₁
  · rw [sub_lt_iff_lt_add, div_lt_iff₀ hT]
    linarith

private lemma sw_eq_one {T t : ℝ} (hT : 0 < T) {k : ℤ} (h₁ : k * T ≤ t)
    (h₂ : t < k * T + T / 2) : sw T t = 1 := by
  have hlt : Int.fract (t / T) < 1 / 2 := by
    rw [fract_eq_of_mem hT h₁ (by linarith), sub_lt_iff_lt_add, div_lt_iff₀ hT]
    linarith
  simp only [sw, hlt, ↓reduceIte]

private lemma sw_eq_neg_one {T t : ℝ} (hT : 0 < T) {k : ℤ} (h₁ : k * T + T / 2 ≤ t)
    (h₂ : t < (k + 1) * T) : sw T t = -1 := by
  have hge : ¬ Int.fract (t / T) < 1 / 2 := by
    rw [fract_eq_of_mem hT (by linarith) h₂, not_lt, le_sub_iff_add_le, le_div_iff₀ hT]
    linarith
  simp only [sw, hge, ↓reduceIte]

private lemma sw_periodic {T : ℝ} (hT : T ≠ 0) : Function.Periodic (sw T) T := by
  intro t
  simp only [sw]
  rw [add_div, div_self hT, Int.fract_add_one]

private lemma measurable_sw (T : ℝ) : Measurable (sw T) := by
  have h : MeasurableSet {t : ℝ | Int.fract (t / T) < 1 / 2} :=
    measurableSet_lt (measurable_fract.comp (measurable_id.div_const T)) measurable_const
  exact Measurable.ite h measurable_const measurable_const

private lemma abs_sw_le (T t : ℝ) : |sw T t| ≤ 1 := by
  unfold sw
  split_ifs <;> norm_num

-- The product of a bounded measurable reference with an integrable input is integrable.
private lemma intervalIntegrable_mul_of_bdd {r V : ℝ → ℝ} {a b C : ℝ} (hr : Measurable r)
    (hC : ∀ t, |r t| ≤ C) (hV : IntervalIntegrable V volume a b) :
    IntervalIntegrable (fun t => r t * V t) volume a b := by
  refine (hV.norm.const_mul C).mono_fun'
    (hr.aestronglyMeasurable.mul hV.def'.aestronglyMeasurable) ?_
  refine Filter.Eventually.of_forall fun t => ?_
  simp only [norm_mul, Real.norm_eq_abs]
  exact mul_le_mul_of_nonneg_right (hC t) (abs_nonneg _)

private lemma intervalIntegrable_sw_mul {T : ℝ} {V : ℝ → ℝ} {a b : ℝ}
    (hV : IntervalIntegrable V volume a b) :
    IntervalIntegrable (fun t => sw T t * V t) volume a b :=
  intervalIntegrable_mul_of_bdd (measurable_sw T) (abs_sw_le T) hV

/-! ## B. Averages against the square wave -/

-- On one period the square wave splits the integral at the half period.
private lemma integral_sw_mul {T : ℝ} (hT : 0 < T) {g : ℝ → ℝ}
    (hg : IntervalIntegrable g volume 0 T) :
    ∫ t in (0 : ℝ)..T, sw T t * g t = (∫ t in (0 : ℝ)..T / 2, g t) - ∫ t in T / 2..T, g t := by
  have hT2 : 0 ≤ T / 2 := by positivity
  have hT2' : T / 2 ≤ T := by linarith
  have hg1 : IntervalIntegrable g volume 0 (T / 2) :=
    hg.mono_set (by rw [uIcc_of_le hT2, uIcc_of_le hT.le]; exact Icc_subset_Icc_right hT2')
  have hg2 : IntervalIntegrable g volume (T / 2) T :=
    hg.mono_set (by rw [uIcc_of_le hT2', uIcc_of_le hT.le]; exact Icc_subset_Icc_left hT2)
  rw [← integral_add_adjacent_intervals (intervalIntegrable_sw_mul hg1)
    (intervalIntegrable_sw_mul hg2)]
  have h1 : ∫ t in (0 : ℝ)..T / 2, sw T t * g t = ∫ t in (0 : ℝ)..T / 2, g t := by
    rw [integral_of_le hT2, integral_of_le hT2, integral_Ioc_eq_integral_Ioo,
      integral_Ioc_eq_integral_Ioo]
    refine setIntegral_congr_fun measurableSet_Ioo fun t ht => ?_
    rw [sw_eq_one hT (k := 0) (by simpa using ht.1.le) (by simpa using ht.2), one_mul]
  have h2 : ∫ t in T / 2..T, sw T t * g t = -∫ t in T / 2..T, g t := by
    rw [← intervalIntegral.integral_neg, integral_of_le hT2', integral_of_le hT2',
      integral_Ioc_eq_integral_Ioo, integral_Ioc_eq_integral_Ioo]
    refine setIntegral_congr_fun measurableSet_Ioo fun t ht => ?_
    rw [sw_eq_neg_one hT (k := 0) (by simpa using ht.1.le) (by simpa using ht.2), neg_one_mul]
  rw [h1, h2, sub_eq_add_neg]

-- Over `N` periods the integral of a periodic product is `N` times its integral over one.
private lemma integral_sw_mul_nat {T : ℝ} (hT : 0 < T) {g : ℝ → ℝ} (hg : Continuous g)
    (hgp : Function.Periodic g T) (N : ℕ) :
    ∫ t in (0 : ℝ)..N * T, sw T t * g t = N * ∫ t in (0 : ℝ)..T, sw T t * g t := by
  have hp : Function.Periodic (fun t => sw T t * g t) T := fun t => by
    simp only [sw_periodic hT.ne' t, hgp t]
  have hi : ∀ t₁ t₂ : ℝ, IntervalIntegrable (fun t => sw T t * g t) volume t₁ t₂ :=
    fun t₁ t₂ => intervalIntegrable_sw_mul (hg.intervalIntegrable t₁ t₂)
  have h := hp.intervalIntegral_add_zsmul_eq (N : ℤ) 0 hi
  simpa [zsmul_eq_mul] using h

private lemma integral_sin_first_half {ω : ℝ} (hω : 0 < ω) {m : ℕ} (hm : 1 ≤ m) (ψ : ℝ) :
    ∫ t in (0 : ℝ)..2 * π / ω / 2, sin (m * ω * t + ψ) = (1 - (-1) ^ m) * cos ψ / (m * ω) := by
  have hm' : (0 : ℝ) < m := by exact_mod_cast hm
  have hc : (m : ℝ) * ω ≠ 0 := by positivity
  rw [integral_comp_mul_add (fun x => sin x) hc ψ, integral_sin]
  have e : (m : ℝ) * ω * (2 * π / ω / 2) + ψ = ψ + ((m : ℤ) : ℝ) * π := by
    push_cast
    field_simp
    ring
  rw [e, cos_add_int_mul_pi, zpow_natCast, mul_zero, zero_add, smul_eq_mul]
  field_simp

private lemma integral_sin_second_half {ω : ℝ} (hω : 0 < ω) {m : ℕ} (hm : 1 ≤ m) (ψ : ℝ) :
    ∫ t in 2 * π / ω / 2..2 * π / ω, sin (m * ω * t + ψ) = ((-1) ^ m - 1) * cos ψ / (m * ω) := by
  have hm' : (0 : ℝ) < m := by exact_mod_cast hm
  have hc : (m : ℝ) * ω ≠ 0 := by positivity
  rw [integral_comp_mul_add (fun x => sin x) hc ψ, integral_sin]
  have e₁ : (m : ℝ) * ω * (2 * π / ω / 2) + ψ = ψ + ((m : ℤ) : ℝ) * π := by
    push_cast
    field_simp
    ring
  have e₂ : (m : ℝ) * ω * (2 * π / ω) + ψ = ψ + ((m : ℤ) : ℝ) * (2 * π) := by
    push_cast
    field_simp
    ring
  rw [e₁, e₂, cos_add_int_mul_pi, cos_add_int_mul_two_pi, zpow_natCast, smul_eq_mul]
  field_simp

-- The average against the square wave of the harmonic `Vm sin (m ω t + ψ)`.
private lemma avg_sw_harmonic {ω : ℝ} (hω : 0 < ω) {N : ℕ} (hN : 1 ≤ N) {m : ℕ} (hm : 1 ≤ m)
    (Vm ψ : ℝ) :
    1 / (N * (2 * π / ω)) * ∫ t in (0 : ℝ)..N * (2 * π / ω),
        sw (2 * π / ω) t * (Vm * sin (m * ω * t + ψ)) =
      (1 - (-1) ^ m) * Vm * cos ψ / (m * π) := by
  have hT : 0 < 2 * π / ω := by positivity
  have hm' : (0 : ℝ) < m := by exact_mod_cast hm
  have hN' : (0 : ℝ) < N := by exact_mod_cast hN
  have hg : Continuous fun t : ℝ => Vm * sin (m * ω * t + ψ) := by fun_prop
  have hgp : Function.Periodic (fun t : ℝ => Vm * sin (m * ω * t + ψ)) (2 * π / ω) := by
    intro t
    have e : (m : ℝ) * ω * (t + 2 * π / ω) + ψ = m * ω * t + ψ + m * (2 * π) := by
      field_simp
      ring
    simp only [e, sin_add_nat_mul_two_pi]
  rw [integral_sw_mul_nat hT hg hgp N, integral_sw_mul hT (hg.intervalIntegrable 0 _),
    intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul,
    integral_sin_first_half hω hm ψ, integral_sin_second_half hω hm ψ]
  field_simp
  ring

private lemma avg_sw_fundamental {ω : ℝ} (hω : 0 < ω) {N : ℕ} (hN : 1 ≤ N) (V₀ φ : ℝ) :
    1 / (N * (2 * π / ω)) * ∫ t in (0 : ℝ)..N * (2 * π / ω),
        sw (2 * π / ω) t * (V₀ * sin (ω * t + φ)) = 2 * V₀ / π * cos φ := by
  have h := avg_sw_harmonic hω hN (le_refl 1) V₀ φ
  simp only [Nat.cast_one, one_mul] at h
  rw [h]
  ring

private lemma avg_sw_const {ω : ℝ} (hω : 0 < ω) (N : ℕ) (c : ℝ) :
    1 / (N * (2 * π / ω)) * ∫ t in (0 : ℝ)..N * (2 * π / ω), sw (2 * π / ω) t * c = 0 := by
  have hT : 0 < 2 * π / ω := by positivity
  have h := integral_sw_mul_nat hT (g := fun _ => c) continuous_const (fun _ => rfl) N
  rw [h, integral_sw_mul hT intervalIntegrable_const, intervalIntegral.integral_const,
    intervalIntegral.integral_const, smul_eq_mul, smul_eq_mul]
  ring

private lemma avg_sw_linear {T : ℝ} (N : ℕ) {V W : ℝ → ℝ} (a b : ℝ)
    (hV : IntervalIntegrable V volume 0 (N * T)) (hW : IntervalIntegrable W volume 0 (N * T)) :
    1 / (N * T) * ∫ t in (0 : ℝ)..N * T, sw T t * (a * V t + b * W t) =
      a * (1 / (N * T) * ∫ t in (0 : ℝ)..N * T, sw T t * V t) +
        b * (1 / (N * T) * ∫ t in (0 : ℝ)..N * T, sw T t * W t) := by
  have e : (fun t => sw T t * (a * V t + b * W t)) =
      fun t => a * (sw T t * V t) + b * (sw T t * W t) := by
    funext t
    ring
  rw [e, intervalIntegral.integral_add ((intervalIntegrable_sw_mul hV).const_mul a)
    ((intervalIntegrable_sw_mul hW).const_mul b), intervalIntegral.integral_const_mul,
    intervalIntegral.integral_const_mul]
  ring

private lemma avg_sw_sum {T : ℝ} (N n : ℕ) (V : Fin n → ℝ → ℝ)
    (hV : ∀ i, IntervalIntegrable (V i) volume 0 (N * T)) :
    1 / (N * T) * ∫ t in (0 : ℝ)..N * T, sw T t * ∑ i, V i t =
      ∑ i, 1 / (N * T) * ∫ t in (0 : ℝ)..N * T, sw T t * V i t := by
  simp_rw [Finset.mul_sum]
  rw [intervalIntegral.integral_finsetSum fun i _ => intervalIntegrable_sw_mul (hV i),
    Finset.mul_sum]

/-! ## C. The quadrature channel and the amplitude and phase -/

private lemma avg_sw_quadrature {ω : ℝ} (hω : 0 < ω) {N : ℕ} (hN : 1 ≤ N) (V₀ φ : ℝ) :
    1 / (N * (2 * π / ω)) * ∫ t in (0 : ℝ)..N * (2 * π / ω),
        sw (2 * π / ω) (t + 2 * π / ω / 4) * (V₀ * sin (ω * t + φ)) = 2 * V₀ / π * sin φ := by
  set T := 2 * π / ω with hTdef
  have hT : 0 < T := by positivity
  set f : ℝ → ℝ := fun u => sw T u * (V₀ * sin (ω * u + (φ - π / 2))) with hfdef
  have hshift : ∀ t, sw T (t + T / 4) * (V₀ * sin (ω * t + φ)) = f (t + T / 4) := by
    intro t
    have e : ω * (t + T / 4) + (φ - π / 2) = ω * t + φ := by
      rw [hTdef]
      field_simp
      ring
    simp only [hfdef, e]
  have hfp : Function.Periodic f T := by
    intro u
    have e : ω * (u + T) + (φ - π / 2) = ω * u + (φ - π / 2) + ((1 : ℕ) : ℝ) * (2 * π) := by
      rw [hTdef]
      field_simp
      push_cast
      ring
    simp only [hfdef, sw_periodic hT.ne' u, e, sin_add_nat_mul_two_pi]
  have hint : ∫ t in (0 : ℝ)..N * T, sw T (t + T / 4) * (V₀ * sin (ω * t + φ)) =
      ∫ t in (0 : ℝ)..N * T, f t := by
    rw [intervalIntegral.integral_congr (g := fun t => f (t + T / 4)) fun t _ => hshift t,
      intervalIntegral.integral_comp_add_right f (T / 4), zero_add, add_comm,
      (hfp.nat_mul N).intervalIntegral_add_eq (T / 4) 0, zero_add]
  rw [hint, hfdef, avg_sw_fundamental hω hN V₀ (φ - π / 2), cos_sub_pi_div_two]

private lemma amplitude_phase_unique {V₀ V₀' φ φ' : ℝ} (h0 : 0 < V₀) (h0' : 0 < V₀') :
    (2 * V₀ / π * cos φ = 2 * V₀' / π * cos φ' ∧ 2 * V₀ / π * sin φ = 2 * V₀' / π * sin φ') ↔
      V₀ = V₀' ∧ ∃ k : ℤ, φ' = φ + 2 * k * π := by
  have hπ : (2 / π : ℝ) ≠ 0 := by positivity
  constructor
  · rintro ⟨hc, hs⟩
    have hc' : V₀ * cos φ = V₀' * cos φ' := by
      refine mul_left_cancel₀ hπ ?_
      calc 2 / π * (V₀ * cos φ) = 2 * V₀ / π * cos φ := by ring
        _ = 2 * V₀' / π * cos φ' := hc
        _ = 2 / π * (V₀' * cos φ') := by ring
    have hs' : V₀ * sin φ = V₀' * sin φ' := by
      refine mul_left_cancel₀ hπ ?_
      calc 2 / π * (V₀ * sin φ) = 2 * V₀ / π * sin φ := by ring
        _ = 2 * V₀' / π * sin φ' := hs
        _ = 2 / π * (V₀' * sin φ') := by ring
    have hsq : V₀ ^ 2 = V₀' ^ 2 := by
      calc V₀ ^ 2 = V₀ ^ 2 * (sin φ ^ 2 + cos φ ^ 2) := by rw [sin_sq_add_cos_sq, mul_one]
        _ = (V₀ * sin φ) ^ 2 + (V₀ * cos φ) ^ 2 := by ring
        _ = (V₀' * sin φ') ^ 2 + (V₀' * cos φ') ^ 2 := by rw [hs', hc']
        _ = V₀' ^ 2 * (sin φ' ^ 2 + cos φ' ^ 2) := by ring
        _ = V₀' ^ 2 := by rw [sin_sq_add_cos_sq, mul_one]
    have hV : V₀ = V₀' := (pow_left_inj₀ h0.le h0'.le two_ne_zero).mp hsq
    subst hV
    have hcos : cos φ = cos φ' := mul_left_cancel₀ h0.ne' hc'
    have hsin : sin φ = sin φ' := mul_left_cancel₀ h0.ne' hs'
    obtain ⟨k, hk⟩ := Real.Angle.angle_eq_iff_two_pi_dvd_sub.mp
      (Real.Angle.cos_sin_inj hcos hsin)
    refine ⟨rfl, -k, ?_⟩
    push_cast
    linarith
  · rintro ⟨rfl, k, rfl⟩
    have e : φ + 2 * k * π = φ + k * (2 * π) := by ring
    rw [e, cos_add_int_mul_two_pi, sin_add_int_mul_two_pi]
    exact ⟨rfl, rfl⟩

/-! ## D. The sinusoidal reference -/

private lemma integral_cos_int_mul {ω : ℝ} (hω : 0 < ω) (N : ℕ) {j : ℤ} (hj : j ≠ 0) (ψ : ℝ) :
    ∫ t in (0 : ℝ)..N * (2 * π / ω), cos (j * ω * t + ψ) = 0 := by
  have hc : (j : ℝ) * ω ≠ 0 := mul_ne_zero (Int.cast_ne_zero.mpr hj) hω.ne'
  rw [integral_comp_mul_add (fun x => cos x) hc ψ, integral_cos]
  have e : (j : ℝ) * ω * (N * (2 * π / ω)) + ψ = ψ + ((j * N : ℤ) : ℝ) * (2 * π) := by
    push_cast
    field_simp
    ring
  rw [e, sin_add_int_mul_two_pi]
  simp

private lemma two_sin_mul_sin (ω t Vm ψ : ℝ) (m : ℕ) :
    2 * sin (ω * t) * (Vm * sin (m * ω * t + ψ)) =
      Vm * (cos (((m : ℝ) - 1) * ω * t + ψ) - cos (((m : ℝ) + 1) * ω * t + ψ)) := by
  have e₁ : ((m : ℝ) - 1) * ω * t + ψ = (m * ω * t + ψ) - ω * t := by ring
  have e₂ : ((m : ℝ) + 1) * ω * t + ψ = (m * ω * t + ψ) + ω * t := by ring
  rw [e₁, e₂, cos_sub (m * ω * t + ψ) (ω * t), cos_add (m * ω * t + ψ) (ω * t)]
  ring

-- The integral against `2 sin (ω t)` of the harmonic `Vm sin (m ω t + ψ)` over `N` periods.
private lemma integral_two_sin_mul {ω : ℝ} (hω : 0 < ω) (N m : ℕ) (Vm ψ : ℝ) :
    ∫ t in (0 : ℝ)..N * (2 * π / ω), 2 * sin (ω * t) * (Vm * sin (m * ω * t + ψ)) =
      Vm * ∫ t in (0 : ℝ)..N * (2 * π / ω), cos (((m : ℝ) - 1) * ω * t + ψ) := by
  have hint : ∀ c : ℝ, IntervalIntegrable (fun t => cos (c * ω * t + ψ)) volume 0
      (N * (2 * π / ω)) := fun c => by
    apply Continuous.intervalIntegrable
    fun_prop
  have hplus : ∫ t in (0 : ℝ)..N * (2 * π / ω), cos (((m : ℝ) + 1) * ω * t + ψ) = 0 := by
    have h := integral_cos_int_mul hω N (j := (m : ℤ) + 1) (by omega) ψ
    push_cast at h
    exact h
  simp_rw [two_sin_mul_sin ω _ Vm ψ m]
  rw [intervalIntegral.integral_const_mul, intervalIntegral.integral_sub (hint _) (hint _), hplus,
    sub_zero]

private lemma avg_sin_fundamental {ω : ℝ} (hω : 0 < ω) {N : ℕ} (hN : 1 ≤ N) (V₀ φ : ℝ) :
    1 / (N * (2 * π / ω)) * ∫ t in (0 : ℝ)..N * (2 * π / ω),
        2 * sin (ω * t) * (V₀ * sin (ω * t + φ)) = V₀ * cos φ := by
  have hN' : (N : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hω' : ω ≠ 0 := hω.ne'
  have h := integral_two_sin_mul hω N 1 V₀ φ
  simp only [Nat.cast_one, one_mul, sub_self, zero_mul, zero_add, intervalIntegral.integral_const,
    sub_zero, smul_eq_mul] at h
  rw [h]
  field_simp

private lemma avg_sin_harmonic_ne {ω : ℝ} (hω : 0 < ω) (N : ℕ) {m : ℕ} (hm : m ≠ 1) (Vm ψ : ℝ) :
    1 / (N * (2 * π / ω)) * ∫ t in (0 : ℝ)..N * (2 * π / ω),
        2 * sin (ω * t) * (Vm * sin (m * ω * t + ψ)) = 0 := by
  have hminus := integral_cos_int_mul hω N (j := (m : ℤ) - 1) (by omega) ψ
  push_cast at hminus
  rw [integral_two_sin_mul hω N m Vm ψ, hminus, mul_zero, mul_zero]

/-! ## E. The output theorem -/

/-- **Square-wave lock-in detection of sinusoids and their harmonics.** Let $\omega > 0$,
$T = 2\pi/\omega$ and let $N \ge 1$ be a natural number. For real $t$, let $s(t) = 1$ when the
fractional part of $t/T$ is less than $1/2$ and $s(t) = -1$ otherwise. For real functions $r$
(a reference) and $V$ (an input) write

$$
D_r[V] = \frac{1}{NT}\int_0^{NT} r(t)\,V(t)\,dt
$$

for the average of $rV$ over $N$ periods, $D = D_s$ for the switching detector and $D_q$ for its
quadrature channel, whose reference is $q(t) = s(t + T/4)$. For all real amplitudes $V_0, V_m$
and phases $\phi, \psi$:

0. $s(t) = 1$ for $kT \le t < kT + T/2$ and $s(t) = -1$ for $kT + T/2 \le t < (k+1)T$, for every
   integer $k$ and real $t$;
1. $D[V_0\sin(\omega t + \phi)] = (2V_0/\pi)\cos\phi$;
2. for every natural number $m \ge 1$,
   $D[V_m\sin(m\omega t + \psi)] = (1 - (-1)^m)V_m\cos\psi/(m\pi)$, which is
   $2V_m\cos\psi/(m\pi)$ for odd $m$ and $0$ for even $m$;
3. $D[c] = 0$ for every real constant $c$;
4. $D[aV + bW] = aD[V] + bD[W]$ for all real $a, b$ and all inputs $V, W$ integrable on
   $[0, NT]$, and $D[\sum_i V_i] = \sum_i D[V_i]$ for every finite family $(V_i)$ of such
   inputs. The quadrature channel gives $D_q[V_0\sin(\omega t + \phi)] = (2V_0/\pi)\sin\phi$.
   For amplitudes $V_0, V_0' > 0$ and phases $\phi, \phi'$, the inputs $V_0\sin(\omega t + \phi)$
   and $V_0'\sin(\omega t + \phi')$ give the same outputs on both channels exactly when
   $V_0 = V_0'$ and $\phi' - \phi$ is an integer multiple of $2\pi$. For $V_0 = 0$ both outputs
   vanish for every $\phi$;
5. with the reference $r(t) = 2\sin(\omega t)$ in place of $s$,
   $D_r[V_0\sin(\omega t + \phi)] = V_0\cos\phi$, and $D_r[V_m\sin(m\omega t + \psi)] = 0$ for
   every natural number $m \ne 1$.

Source: derived here, for the output formula of the switching detector in J. Stoltenberg and
O. E. Vilches, *Appendix D: The Phase Sensitive (Lock-In) Detector*, Physics 111B
Experimentation Lab, University of California, Berkeley (1995, revised 1997),
https://experimentationlab.berkeley.edu/appendices/LLS-Appendix-D-the-Phase-Sensitive-Lock-In-Detector/,
which is stated there for the average over one reference period, as part 1 with $N = 1$. -/
theorem switchingDetector_output {ω : ℝ} (hω : 0 < ω) {N : ℕ} (hN : 1 ≤ N) :
    let T := 2 * π / ω
    let s : ℝ → ℝ := fun t => if Int.fract (t / T) < 1 / 2 then 1 else -1
    let D : (ℝ → ℝ) → (ℝ → ℝ) → ℝ := fun r V =>
      1 / (N * T) * ∫ t in (0 : ℝ)..N * T, r t * V t
    (∀ (k : ℤ) (t : ℝ), k * T ≤ t → t < k * T + T / 2 → s t = 1) ∧
    (∀ (k : ℤ) (t : ℝ), k * T + T / 2 ≤ t → t < (k + 1) * T → s t = -1) ∧
    (∀ V₀ φ : ℝ, D s (fun t => V₀ * sin (ω * t + φ)) = 2 * V₀ / π * cos φ) ∧
    (∀ m : ℕ, 1 ≤ m → ∀ Vm ψ : ℝ,
      D s (fun t => Vm * sin (m * ω * t + ψ)) = (1 - (-1) ^ m) * Vm * cos ψ / (m * π) ∧
      (Odd m → D s (fun t => Vm * sin (m * ω * t + ψ)) = 2 * Vm * cos ψ / (m * π)) ∧
      (Even m → D s (fun t => Vm * sin (m * ω * t + ψ)) = 0)) ∧
    (∀ c : ℝ, D s (fun _ => c) = 0) ∧
    (∀ (a b : ℝ) (V W : ℝ → ℝ), IntervalIntegrable V volume 0 (N * T) →
      IntervalIntegrable W volume 0 (N * T) →
      D s (fun t => a * V t + b * W t) = a * D s V + b * D s W) ∧
    (∀ (n : ℕ) (V : Fin n → ℝ → ℝ), (∀ i, IntervalIntegrable (V i) volume 0 (N * T)) →
      D s (fun t => ∑ i, V i t) = ∑ i, D s (V i)) ∧
    (∀ V₀ φ : ℝ,
      D (fun t => s (t + T / 4)) (fun t => V₀ * sin (ω * t + φ)) = 2 * V₀ / π * sin φ) ∧
    (∀ V₀ φ V₀' φ' : ℝ, 0 < V₀ → 0 < V₀' →
      (D s (fun t => V₀ * sin (ω * t + φ)) = D s (fun t => V₀' * sin (ω * t + φ')) ∧
          D (fun t => s (t + T / 4)) (fun t => V₀ * sin (ω * t + φ)) =
            D (fun t => s (t + T / 4)) (fun t => V₀' * sin (ω * t + φ')) ↔
        V₀ = V₀' ∧ ∃ k : ℤ, φ' = φ + 2 * k * π)) ∧
    (∀ φ : ℝ, D s (fun t => 0 * sin (ω * t + φ)) = 0 ∧
      D (fun t => s (t + T / 4)) (fun t => 0 * sin (ω * t + φ)) = 0) ∧
    (∀ V₀ φ : ℝ, D (fun t => 2 * sin (ω * t)) (fun t => V₀ * sin (ω * t + φ)) = V₀ * cos φ) ∧
    (∀ m : ℕ, m ≠ 1 → ∀ Vm ψ : ℝ,
      D (fun t => 2 * sin (ω * t)) (fun t => Vm * sin (m * ω * t + ψ)) = 0) := by
  intro T s D
  have hT : 0 < T := by positivity
  have hfund : ∀ V₀ φ : ℝ, D s (fun t => V₀ * sin (ω * t + φ)) = 2 * V₀ / π * cos φ :=
    fun V₀ φ => avg_sw_fundamental hω hN V₀ φ
  have hquad : ∀ V₀ φ : ℝ,
      D (fun t => s (t + T / 4)) (fun t => V₀ * sin (ω * t + φ)) = 2 * V₀ / π * sin φ :=
    fun V₀ φ => avg_sw_quadrature hω hN V₀ φ
  have hharm : ∀ m : ℕ, 1 ≤ m → ∀ Vm ψ : ℝ,
      D s (fun t => Vm * sin (m * ω * t + ψ)) = (1 - (-1) ^ m) * Vm * cos ψ / (m * π) :=
    fun m hm Vm ψ => avg_sw_harmonic hω hN hm Vm ψ
  refine ⟨fun k t h₁ h₂ => sw_eq_one hT h₁ h₂, fun k t h₁ h₂ => sw_eq_neg_one hT h₁ h₂, hfund,
    fun m hm Vm ψ => ⟨hharm m hm Vm ψ, fun hodd => ?_, fun heven => ?_⟩, fun c => ?_,
    fun a b V W hV hW => ?_, fun n V hV => ?_, hquad, fun V₀ φ V₀' φ' h0 h0' => ?_,
    fun φ => ?_, fun V₀ φ => ?_, fun m hm Vm ψ => ?_⟩
  · rw [hharm m hm Vm ψ, hodd.neg_one_pow]
    ring
  · rw [hharm m hm Vm ψ, heven.neg_one_pow]
    ring
  · exact avg_sw_const hω N c
  · exact avg_sw_linear N a b hV hW
  · exact avg_sw_sum N n V hV
  · rw [hfund, hfund, hquad, hquad]
    exact amplitude_phase_unique h0 h0'
  · rw [hfund, hquad, mul_zero, zero_div, zero_mul, zero_mul]
    exact ⟨rfl, rfl⟩
  · exact avg_sin_fundamental hω hN V₀ φ
  · exact avg_sin_harmonic_ne hω N hm Vm ψ

end PhyslibExt.Instrumentation.SwitchingPhaseSensitiveDetector
