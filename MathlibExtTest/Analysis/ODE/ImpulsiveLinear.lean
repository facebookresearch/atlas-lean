/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Analysis.ODE.ImpulsiveLinear
public import Mathlib.Analysis.SpecialFunctions.Log.Basic

/-!
# Tests for linear impulsive equations with periodic pulses

All examples use the input `a = 3`, the rate `b = 2`, the fraction `θ = 1/3` and the period
`τ = log 2`, so that `e^{-bτ} = 1/4`:

* `fixedPoint 3 2 (1/3) (log 2) = 9/10` and `periodicMax 3 2 (1/3) (log 2) = 27/20`;
* the periodic solution takes the value `6/5` half way through the periods `(-τ, 0]`, `(0, τ]`
  and `(τ, 2τ]`, and the value `27/20` at the pulse time `τ`;
* `w(t) = (2/3)^⌈t/τ⌉₊ e^{-2t}` solves the impulsive equation with input `0` (`isSolution_w`) and
  not the one with input `3`;
* `w₂`, equal to `2/3` on `(0, τ]` and to `4 w` after `τ`, does not solve the equation with
  input `0`: it is constant on `(0, τ)`;
* the constant `1` (no jump), the function `(2/3)^(⌈t/τ⌉₊ - 1)` (equal to `1` on `(-∞, τ]`, so no
  jump at `t = 0`) and the indicator of `(τ/2, τ)` (not left-continuous at `τ`) are not pulsed.
* `w` changed to `5` before `0` is still pulsed (left continuity is asked only at the pulse times
  `(k + 1) τ`), and `e^{-2t}`, which solves `u' = -2 u` but does not jump at `0`, is not a solution
  with input `0`.
-/

@[expose] public section

open Real Set Filter Topology
open MathlibExt.Analysis.ODE.ImpulsiveLinear

namespace MathlibExtTest.Analysis.ODE.ImpulsiveLinear

private theorem log_two_pos' : 0 < log 2 := log_pos (by norm_num)

private theorem exp_neg_two_log_two : exp (-2 * log 2) = 1 / 4 := by
  rw [show -2 * log 2 = log ((2 : ℝ) ^ (-2 : ℤ)) by rw [Real.log_zpow]; push_cast; ring,
    exp_log (by positivity)]
  norm_num

private theorem exp_neg_log_two : exp (-2 * (log 2 / 2)) = 1 / 2 := by
  rw [show -2 * (log 2 / 2) = log ((2 : ℝ)⁻¹) by rw [Real.log_inv]; ring, exp_log (by positivity)]
  norm_num

/-- The post-pulse value of the periodic solution is `9/10`. -/
theorem fixedPoint_eq : fixedPoint 3 2 (1 / 3) (log 2) = 9 / 10 := by
  rw [fixedPoint, exp_neg_two_log_two]; norm_num

/-- The value of the periodic solution at the pulse times is `27/20`. -/
theorem periodicMax_eq : periodicMax 3 2 (1 / 3) (log 2) = 27 / 20 := by
  rw [periodicMax, exp_neg_two_log_two]; norm_num

private theorem ceil_div (q : ℝ) (z : ℤ) (hz : (z : ℝ) - 1 < q ∧ q ≤ z) :
    ⌈q * log 2 / log 2⌉ = z := by
  rw [mul_div_assoc, div_self log_two_pos'.ne', mul_one, Int.ceil_eq_iff]; exact hz

/-- Half way through `(0, τ]` the periodic solution is `3/2 + (9/10 - 3/2)/2 = 6/5`. -/
theorem periodicSolution_half :
    periodicSolution 3 2 (1 / 3) (log 2) (log 2 / 2) = 6 / 5 := by
  have h := ceil_div (1 / 2) 1 (by norm_num)
  rw [show (1 : ℝ) / 2 * log 2 = log 2 / 2 by ring] at h
  rw [periodicSolution, h, fixedPoint_eq]
  push_cast
  rw [show log 2 / 2 - ((1 : ℝ) - 1) * log 2 = log 2 / 2 by ring, exp_neg_log_two]
  norm_num

/-- Half way through `(τ, 2τ]` the periodic solution is again `6/5`. -/
theorem periodicSolution_three_halves :
    periodicSolution 3 2 (1 / 3) (log 2) (3 * log 2 / 2) = 6 / 5 := by
  have h := ceil_div (3 / 2) 2 (by norm_num)
  rw [show (3 : ℝ) / 2 * log 2 = 3 * log 2 / 2 by ring] at h
  rw [periodicSolution, h, fixedPoint_eq]
  push_cast
  rw [show 3 * log 2 / 2 - ((2 : ℝ) - 1) * log 2 = log 2 / 2 by ring, exp_neg_log_two]
  norm_num

/-- Half way through `(-τ, 0]` the periodic solution is again `6/5`. -/
theorem periodicSolution_neg_half :
    periodicSolution 3 2 (1 / 3) (log 2) (-(log 2 / 2)) = 6 / 5 := by
  have h := ceil_div (-1 / 2) 0 (by norm_num)
  rw [show (-1 : ℝ) / 2 * log 2 = -(log 2 / 2) by ring] at h
  rw [periodicSolution, h, fixedPoint_eq]
  push_cast
  rw [show -(log 2 / 2) - ((0 : ℝ) - 1) * log 2 = log 2 / 2 by ring, exp_neg_log_two]
  norm_num

/-- At the pulse time `τ` the periodic solution is `3/2 + (9/10 - 3/2)/4 = 27/20`. -/
theorem periodicSolution_period :
    periodicSolution 3 2 (1 / 3) (log 2) (log 2) = 27 / 20 := by
  have h := ceil_div 1 1 (by norm_num)
  rw [one_mul] at h
  rw [periodicSolution, h, fixedPoint_eq]
  push_cast
  rw [show log 2 - ((1 : ℝ) - 1) * log 2 = log 2 by ring, exp_neg_two_log_two]
  norm_num

/-- A solution of the impulsive equation with input `0`: `w(t) = (2/3)^⌈t/τ⌉₊ e^{-2t}`. -/
noncomputable def w (t : ℝ) : ℝ := (2 / 3 : ℝ) ^ ⌈t / log 2⌉₊ * exp (-2 * t)

private theorem ceil_of_mem (k : ℕ) {t : ℝ} (ht : t ∈ Ioc (k * log 2) ((k + 1) * log 2)) :
    ⌈t / log 2⌉₊ = k + 1 := by
  rw [Nat.ceil_eq_iff (by omega)]
  push_cast
  constructor
  · rw [lt_div_iff₀ log_two_pos']; exact ht.1
  · rw [div_le_iff₀ log_two_pos']; exact ht.2

private theorem w_eq (k : ℕ) {t : ℝ} (ht : t ∈ Ioc (k * log 2) ((k + 1) * log 2)) :
    w t = (2 / 3 : ℝ) ^ (k + 1) * exp (-2 * t) := by
  rw [w, ceil_of_mem k ht]

private theorem w_mul (k : ℕ) : w (k * log 2) = (2 / 3 : ℝ) ^ k * exp (-2 * (k * log 2)) := by
  rw [w, mul_div_assoc, div_self log_two_pos'.ne', mul_one, Nat.ceil_natCast]

/-- `w` solves `u' = -2 u` with `u(kτ⁺) = (2/3) u(kτ)`. -/
theorem isSolution_w : IsSolution 0 2 (1 / 3) (log 2) w := by
  have hτ := log_two_pos'
  set F : ℕ → ℝ → ℝ := fun k t => (2 / 3 : ℝ) ^ (k + 1) * exp (-2 * t)
  have hF : ∀ k, Continuous (F k) := fun k => by fun_prop
  refine ⟨⟨fun k => ?_, fun k => ?_⟩, fun k t ht => ?_⟩
  · have hlt : (k : ℝ) * log 2 < (k + 1) * log 2 := by nlinarith
    refine ((hF k).continuousWithinAt).congr_of_eventuallyEq ?_ ?_
    · filter_upwards [Ioc_mem_nhdsLE hlt] with s hs using w_eq k hs
    · exact w_eq k ⟨hlt, le_rfl⟩
  · have hlt : (k : ℝ) * log 2 < (k + 1) * log 2 := by nlinarith
    have hval : (1 - 1 / 3) * w (k * log 2) = F k (k * log 2) := by
      rw [w_mul]; simp only [F, pow_succ]; ring
    rw [hval]
    refine Tendsto.congr' ?_ (((hF k).tendsto _).mono_left nhdsWithin_le_nhds)
    filter_upwards [Ioo_mem_nhdsGT hlt] with s hs
    exact (w_eq k ⟨hs.1, hs.2.le⟩).symm
  · have hd : HasDerivAt (F k) ((2 / 3 : ℝ) ^ (k + 1) * (exp (-2 * t) * (-2 * 1))) t :=
      (((hasDerivAt_id t).const_mul (-2)).exp).const_mul _
    have hev : w =ᶠ[𝓝 t] F k := by
      filter_upwards [Ioo_mem_nhds ht.1 ht.2] with s hs using w_eq k ⟨hs.1, hs.2.le⟩
    refine (hd.congr_of_eventuallyEq hev).congr_deriv ?_
    rw [w_eq k ⟨ht.1, ht.2.le⟩]; ring

/-- `w` does not solve the impulsive equation with input `3`. -/
theorem not_isSolution_w : ¬ IsSolution 3 2 (1 / 3) (log 2) w := by
  intro h
  have hτ := log_two_pos'
  have hmem : log 2 / 2 ∈ Ioo (((0 : ℕ) : ℝ) * log 2) ((((0 : ℕ) : ℝ) + 1) * log 2) := by
    simp only [CharP.cast_eq_zero, zero_mul, zero_add, one_mul]; constructor <;> linarith
  have h1 := h.hasDerivAt 0 _ hmem
  have h2 := isSolution_w.hasDerivAt 0 _ hmem
  have := h1.unique h2
  linarith

/-- `w₂` equals `2/3` on `(0, τ]` and `4 w` after `τ`. -/
noncomputable def w₂ (t : ℝ) : ℝ :=
  if t ≤ log 2 then (2 / 3 : ℝ) ^ ⌈t / log 2⌉₊ else 4 * w t

/-- `w₂` does not solve the impulsive equation with input `0`: it is constant on `(0, τ)`. -/
theorem not_isSolution_w₂ : ¬ IsSolution 0 2 (1 / 3) (log 2) w₂ := by
  intro h
  have hτ := log_two_pos'
  have hmem : log 2 / 2 ∈ Ioo (((0 : ℕ) : ℝ) * log 2) ((((0 : ℕ) : ℝ) + 1) * log 2) := by
    simp only [CharP.cast_eq_zero, zero_mul, zero_add, one_mul]; constructor <;> linarith
  have hconst : w₂ =ᶠ[𝓝 (log 2 / 2)] fun _ => 2 / 3 := by
    filter_upwards [Ioo_mem_nhds (show 0 < log 2 / 2 by linarith)
      (show log 2 / 2 < log 2 by linarith)] with s hs
    have : ⌈s / log 2⌉₊ = 1 := by
      rw [Nat.ceil_eq_iff one_ne_zero]
      simp only [tsub_self, CharP.cast_eq_zero, Nat.cast_one]
      exact ⟨div_pos hs.1 hτ, by rw [div_le_one hτ]; exact hs.2.le⟩
    simp only [w₂, hs.2.le, ↓reduceIte, this, pow_one]
  have h1 := h.hasDerivAt 0 _ hmem
  have h2 := (hasDerivAt_const (log 2 / 2) (2 / 3 : ℝ)).congr_of_eventuallyEq hconst
  have := h1.unique h2
  rw [hconst.eq_of_nhds] at this
  norm_num at this

/-- The constant `1` does not jump at the pulse times, so it is not pulsed. -/
theorem not_isPulsed_one : ¬ IsPulsed (1 / 3) (log 2) (fun _ => 1) := by
  intro h
  have := tendsto_nhds_unique (h.jump 0) (tendsto_const_nhds (x := (1 : ℝ)))
  norm_num at this

/-- `(2/3)^(⌈t/τ⌉₊ - 1)` equals `1` on `(-∞, τ]`, so it does not jump at `t = 0` and is not
pulsed. -/
theorem not_isPulsed_noJumpAtZero :
    ¬ IsPulsed (1 / 3) (log 2) (fun t => (2 / 3 : ℝ) ^ (⌈t / log 2⌉₊ - 1)) := by
  intro h
  have hτ := log_two_pos'
  have h0 := h.jump 0
  simp only [CharP.cast_eq_zero, zero_mul, zero_div, Nat.ceil_zero, zero_tsub, pow_zero,
    mul_one] at h0
  have hev : (fun t => (2 / 3 : ℝ) ^ (⌈t / log 2⌉₊ - 1)) =ᶠ[𝓝[>] 0] fun _ => 1 := by
    filter_upwards [Ioo_mem_nhdsGT hτ] with s hs
    have : ⌈s / log 2⌉₊ = 1 := by
      rw [Nat.ceil_eq_iff one_ne_zero]
      simp only [tsub_self, CharP.cast_eq_zero, Nat.cast_one]
      constructor
      · exact div_pos hs.1 hτ
      · rw [div_le_one hτ]; exact hs.2.le
    rw [this]; simp
  have := tendsto_nhds_unique (h0.congr' hev) tendsto_const_nhds
  norm_num at this

/-- The indicator of `(τ/2, τ)` is not left-continuous at `τ`, so it is not pulsed. -/
theorem not_isPulsed_indicator :
    ¬ IsPulsed (1 / 3) (log 2) (Set.indicator (Ioo (log 2 / 2) (log 2)) fun _ => 1) := by
  intro h
  have hτ := log_two_pos'
  have h0 := h.left 0
  simp only [CharP.cast_eq_zero, zero_add, one_mul] at h0
  have hval : Set.indicator (Ioo (log 2 / 2) (log 2)) (fun _ => (1 : ℝ)) (log 2) = 0 :=
    Set.indicator_of_notMem (fun hm : log 2 ∈ Ioo (log 2 / 2) (log 2) => lt_irrefl _ hm.2) _
  rw [ContinuousWithinAt, hval] at h0
  have h1 := h0.mono_left (nhdsWithin_mono _ Iio_subset_Iic_self)
  have hev : Set.indicator (Ioo (log 2 / 2) (log 2)) (fun _ => (1 : ℝ)) =ᶠ[𝓝[<] (log 2)]
      fun _ => 1 := by
    filter_upwards [Ioo_mem_nhdsLT (show log 2 / 2 < log 2 by linarith)] with s hs
    exact Set.indicator_of_mem hs _
  have := tendsto_nhds_unique (h1.congr' hev) tendsto_const_nhds
  norm_num at this


/-- `w` changed to `5` before `0` is still pulsed: left continuity is asked only at the pulse
times `(k + 1) τ`, so the values before `0` are free. -/
theorem isPulsed_w_history : IsPulsed (1 / 3) (log 2) (fun t => if t < 0 then 5 else w t) := by
  have hτ := log_two_pos'
  have heq : ∀ t : ℝ, 0 ≤ t → (if t < 0 then (5 : ℝ) else w t) = w t :=
    fun t ht => by simp [not_lt.2 ht]
  refine ⟨fun k => ?_, fun k => ?_⟩
  · have hpos : 0 < ((k : ℝ) + 1) * log 2 := mul_pos (by positivity) hτ
    refine (isSolution_w.pulsed.left k).congr_of_eventuallyEq ?_ (heq _ hpos.le)
    filter_upwards [Ioc_mem_nhdsLE hpos] with s hs using heq s hs.1.le
  · have hk : 0 ≤ (k : ℝ) * log 2 := mul_nonneg (Nat.cast_nonneg k) hτ.le
    rw [heq _ hk]
    refine (isSolution_w.pulsed.jump k).congr' ?_
    filter_upwards [self_mem_nhdsWithin] with s hs using (heq s (hk.trans (le_of_lt hs))).symm

/-- `e^{-2t}` solves `u' = -2 u` between the pulses but does not jump at `t = 0`, so it is not a
solution of the impulsive equation with input `0`. -/
theorem not_isSolution_exp_neg_two_mul :
    ¬ IsSolution 0 2 (1 / 3) (log 2) (fun t => exp (-2 * t)) := by
  intro h
  have h0 := h.pulsed.jump 0
  have := tendsto_nhds_unique h0
    (((by fun_prop : Continuous fun t : ℝ => exp (-2 * t)).tendsto _).mono_left nhdsWithin_le_nhds)
  norm_num at this

end MathlibExtTest.Analysis.ODE.ImpulsiveLinear
