/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.MeasureTheory.Integral.Bochner.Set
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.MeasureTheory.Function.LpSeminorm.Indicator

/-!
# Cubic-width spikes tested in the unit interval

A spike of height $k$ and width $k^{-3}$ has squared $L^2$ norm $1/k$. This controls its
pairing with square-integrable functions, but not with every integrable function.
-/

public section

open MeasureTheory Set Filter
open scoped Topology ENNReal

namespace MeasureTheory

local notation "unitSeg" => Set.Icc (0 : ℝ) 1
local notation "seg" => (fun k : ℝ ↦ Set.Icc 0 (k⁻¹ ^ 3))
local notation "spike" => (fun k : ℝ ↦ Set.indicator (seg k) (fun _ ↦ k))

private lemma segment_subset {k : ℝ} (hk : 1 ≤ k) : seg k ⊆ unitSeg := by
  exact Icc_subset_Icc_right (pow_le_one₀ (by positivity) (inv_le_one_of_one_le₀ hk))

private lemma spike_square_integral {k : ℝ} (hk : 1 ≤ k) :
    (∫ x in unitSeg, ‖spike k x‖ ^ (2 : ℝ)) = k⁻¹ := by
  have he (x : ℝ) : ‖spike k x‖ ^ (2 : ℝ) = (seg k).indicator (fun _ ↦ k ^ 2) x := by
    by_cases hx : x ∈ seg k
    · simp only [indicator_of_mem hx, Real.norm_of_nonneg (by linarith : 0 ≤ k), Real.rpow_two]
    · simp only [indicator_of_notMem hx, norm_zero, Real.zero_rpow (by norm_num : (2 : ℝ) ≠ 0)]
  simp_rw [he]
  rw [setIntegral_indicator measurableSet_Icc, inter_eq_right.mpr (segment_subset hk),
    setIntegral_const, Real.volume_real_Icc_of_le (by positivity), sub_zero, smul_eq_mul]
  field_simp

/-- **Cubic-width spikes have vanishing pairings with all square-integrable tests.**
For each positive integer $k$, put $g_k=k\mathbf 1_{[0,k^{-3}]}$. For every real or complex
$f\in L^2([0,1])$, the Lebesgue integral of $f g_k$ over $[0,1]$ tends to zero as $k$ tends
to infinity. Here $k=n+1$ so that the index starts at one.

Source: posed as an exercise in Richard F. Bass, *Real Analysis for Graduate Students*,
version 5.0, §15.5, Exercise 15.9(1), p. 156, https://bass.math.uconn.edu/.
The exercise leaves the scalar field unspecified; the formulation covering both real and complex
tests is proved here. -/
theorem tendsto_pairing_cubic_spikes_of_memLp_two {𝕜 : Type*} [RCLike 𝕜] {f : ℝ → 𝕜}
    (hf : MemLp f 2 (volume.restrict unitSeg)) :
    Tendsto (fun n : ℕ ↦ ∫ x in unitSeg, f x * (spike ((n : ℝ) + 1) x : 𝕜)) atTop (𝓝 0) := by
  let C := (∫ x in unitSeg, ‖f x‖ ^ (2 : ℝ)) ^ (1 / 2 : ℝ)
  have hb (k : ℝ) (hk : 1 ≤ k) :
      ‖∫ x in unitSeg, f x * (spike k x : 𝕜)‖ ≤ C * (k⁻¹ ^ (1 / 2 : ℝ)) := by
    have hm : MemLp (spike k) 2 (volume.restrict unitSeg) :=
      (memLp_const k).indicator measurableSet_Icc.nullMeasurableSet
    have hh := integral_mul_norm_le_Lp_mul_Lq Real.HolderConjugate.two_two
      (show MemLp (fun x ↦ ‖f x‖) (ENNReal.ofReal 2) _ by simpa using hf.norm)
      (show MemLp (spike k) (ENNReal.ofReal 2) _ by simpa using hm)
    rw [spike_square_integral hk] at hh
    apply (norm_integral_le_integral_norm _).trans
    simpa only [C, norm_mul, RCLike.norm_ofReal, Real.norm_eq_abs, abs_norm] using hh
  have ht := tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)
  have hp := (Real.continuous_rpow_const (by norm_num : 0 ≤ (1 / 2 : ℝ))).continuousAt.tendsto
    |>.comp ht
  apply tendsto_zero_iff_norm_tendsto_zero.mpr
  apply squeeze_zero (fun _ ↦ norm_nonneg _) (fun n ↦ hb _ (le_add_of_nonneg_left (by positivity)))
  simpa [one_div, Function.comp_def] using hp.const_mul C

/-- **An integrable power test pairs to three with every cubic-width spike.**
The real power $f(x)=x^{-2/3}$ is Lebesgue integrable on $[0,1]$, with the value at the
origin immaterial. For each positive integer $k$, the integral of $f$ times
$k\mathbf 1_{[0,k^{-3}]}$ on $[0,1]$ equals three.

Source: the failure for some integrable test is posed as an exercise in Richard F. Bass,
*Real Analysis for Graduate Students*, version 5.0, §15.5, Exercise 15.9(2), p. 156,
https://bass.math.uconn.edu/. The hint on p. 441 builds a series of dyadic spikes; the power
witness and its constant pairing are derived here. -/
theorem integrable_power_pairing_cubic_spikes :
    IntegrableOn (fun x : ℝ ↦ x ^ (-2 / 3 : ℝ)) unitSeg ∧
      ∀ n : ℕ, (∫ x in unitSeg, x ^ (-2 / 3 : ℝ) * spike ((n : ℝ) + 1) x) = 3 := by
  constructor
  · exact (intervalIntegrable_iff_integrableOn_Icc_of_le (f := fun x : ℝ ↦ x ^ (-2 / 3 : ℝ))
      zero_le_one).mp (intervalIntegral.intervalIntegrable_rpow' (by norm_num))
  intro n
  let k : ℝ := n + 1
  have hk : 1 ≤ k := le_add_of_nonneg_left (Nat.cast_nonneg n)
  have hkp : 0 < k := by linarith
  have he (x : ℝ) : x ^ (-2 / 3 : ℝ) * spike k x =
      (seg k).indicator (fun y ↦ y ^ (-2 / 3 : ℝ) * k) x := by
    by_cases hx : x ∈ seg k
    · simp only [indicator_of_mem hx]
    · simp only [indicator_of_notMem hx, mul_zero]
  change (∫ x in unitSeg, x ^ (-2 / 3 : ℝ) * spike k x) = 3
  simp_rw [he]
  rw [setIntegral_indicator measurableSet_Icc, inter_eq_right.mpr (segment_subset hk),
    integral_mul_const, integral_Icc_eq_integral_Ioc,
    ← intervalIntegral.integral_of_le (by positivity), integral_rpow (.inl (by norm_num))]
  have hp : (k⁻¹ ^ 3) ^ (1 / 3 : ℝ) = k⁻¹ := by
    rw [← Real.rpow_natCast_mul (by positivity)]
    norm_num
  rw [show (-2 / 3 : ℝ) + 1 = 1 / 3 by norm_num, hp,
    Real.zero_rpow (by norm_num : (1 / 3 : ℝ) ≠ 0), sub_zero]
  field_simp

/-- **Cubic-width spikes do not have vanishing pairings with all integrable tests.**
There is a real $f\in L^1([0,1])$ for which the integrals of $f$ times the height-$k$
indicator of $[0,k^{-3}]$ fail to tend to zero, as $k$ runs over the positive integers.

Source: posed as an exercise in Richard F. Bass, *Real Analysis for Graduate Students*,
version 5.0, §15.5, Exercise 15.9(2), p. 156, https://bass.math.uconn.edu/. The hint on p. 441
uses a dyadic series; here a different witness gives the same nonzero pairing at every index. -/
theorem exists_integrable_not_tendsto_pairing_cubic_spikes :
    ∃ f : ℝ → ℝ, IntegrableOn f unitSeg ∧
      ¬Tendsto (fun n : ℕ ↦ ∫ x in unitSeg, f x * spike ((n : ℝ) + 1) x) atTop (𝓝 0) := by
  obtain ⟨hi, hp⟩ := integrable_power_pairing_cubic_spikes
  refine ⟨_, hi, fun h ↦ ?_⟩
  simp_rw [hp] at h
  exact (by norm_num : (3 : ℝ) ≠ 0) (tendsto_nhds_unique tendsto_const_nhds h)

end MeasureTheory
