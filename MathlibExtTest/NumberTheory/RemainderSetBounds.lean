/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.NumberTheory.RemainderSetBounds

/-!
# Tests for the asymptotic remainder count

The error estimate on even inputs has the same asymptotic scale, and normalizing
`remainderCount (2 * n)` by `n` gives the limit `2 * remainderConstant`.
-/

namespace MathlibExtTest.NumberTheory.RemainderSetBounds

open MetaMathlibExt Filter Asymptotics

example :
    (fun n : ℕ => (remainderCount (2 * n) : ℝ) - 2 * remainderConstant * n) =O[atTop]
      (fun n : ℕ => (n : ℝ) / (Real.log n * Real.log (Real.log n))) := by
  have hd : Tendsto (fun n : ℕ => 2 * n) atTop atTop := by
    apply tendsto_atTop.mpr
    intro b
    filter_upwards [eventually_ge_atTop b] with n hn
    omega
  have h := remainderCount_asymptotic.1.comp_tendsto hd
  have hscale : (fun n : ℕ => ((2 * n : ℕ) : ℝ) /
      (Real.log (2 * n : ℕ) * Real.log (Real.log (2 * n : ℕ)))) =O[atTop]
      (fun n : ℕ => (n : ℝ) / (Real.log n * Real.log (Real.log n))) := by
    apply IsBigO.of_bound 2
    have hlog : Tendsto (fun n : ℕ => Real.log n) atTop atTop :=
      Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
    filter_upwards [eventually_gt_atTop 0,
      hlog.eventually (eventually_ge_atTop 2)] with n hn hL
    have hn0 : (0 : ℝ) < n := by exact_mod_cast hn
    have hL0 : 0 < Real.log n := by linarith
    have hLL0 : 0 < Real.log (Real.log n) := Real.log_pos (by linarith)
    have hnn : (n : ℝ) ≤ (2 * n : ℕ) := by push_cast; linarith
    have hlogle := Real.log_le_log hn0 hnn
    have hloglogle := Real.log_le_log hL0 hlogle
    have hL2 : 0 < Real.log (2 * n : ℕ) := lt_of_lt_of_le hL0 hlogle
    have hLL2 : 0 < Real.log (Real.log (2 * n : ℕ)) :=
      lt_of_lt_of_le hLL0 hloglogle
    rw [Real.norm_of_nonneg (by positivity), Real.norm_of_nonneg (by positivity)]
    calc
      _ ≤ ((2 * n : ℕ) : ℝ) / (Real.log n * Real.log (Real.log n)) :=
        div_le_div_of_nonneg_left (by positivity) (mul_pos hL0 hLL0)
          (mul_le_mul hlogle hloglogle hLL0.le hL2.le)
      _ = _ := by push_cast; ring
  convert h.trans hscale using 1
  ext n
  simp only [Function.comp_apply]
  push_cast
  ring

example : Tendsto (fun n : ℕ => (remainderCount (2 * n) : ℝ) / n) atTop
    (nhds (2 * remainderConstant)) := by
  have hd : Tendsto (fun n : ℕ => 2 * n) atTop atTop := by
    apply tendsto_atTop.mpr
    intro b
    filter_upwards [eventually_ge_atTop b] with n hn
    omega
  have h : Tendsto (fun n : ℕ => 2 * ((remainderCount (2 * n) : ℝ) / (2 * n : ℕ)))
      atTop (nhds (2 * remainderConstant)) :=
    tendsto_const_nhds.mul (remainderCount_asymptotic.2.comp hd)
  apply h.congr'
  filter_upwards [eventually_gt_atTop 0] with n hn
  have hn0 : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  push_cast
  field_simp

end MathlibExtTest.NumberTheory.RemainderSetBounds
