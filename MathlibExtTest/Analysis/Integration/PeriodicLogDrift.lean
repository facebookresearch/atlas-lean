/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import MathlibExt.Analysis.Integration.PeriodicLogDrift
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Sinc
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

open Filter Set Real MeasureTheory intervalIntegral
open scoped Topology

private lemma abs_sin_period : Function.Periodic (fun t : ℝ => |sin t|) π := fun t => by
  simp [sin_add_pi]

private lemma abs_sin_mean : (∫ t in (0 : ℝ)..π, |sin t|) = 2 := by
  rw [integral_congr (g := sin) ?_, integral_sin]; norm_num
  rw [uIcc_of_le pi_pos.le]; intro t ht
  exact abs_of_nonneg (sin_nonneg_of_nonneg_of_le_pi ht.1 ht.2)

private lemma abs_sinc_drift : ∃ C B : ℝ, 0 ≤ B ∧ ∀ R ≥ 1,
    |(∫ t in (1 : ℝ)..R, |sinc t|) - (2 / π) * log R - C| ≤ B / R := by
  obtain ⟨C, B, hB, h⟩ := abs_sin_period.exists_log_drift_bound pi_pos continuous_sin.abs
  refine ⟨C, B, hB, fun R hR => ?_⟩
  have he : (∫ t in (1 : ℝ)..R, |sinc t|) = ∫ t in (1 : ℝ)..R, |sin t| / t := by
    apply integral_congr; rw [uIcc_of_le hR]; intro t ht
    have hp := zero_lt_one.trans_le ht.1
    change |sinc t| = _; rw [sinc_of_ne_zero hp.ne', abs_div, abs_of_pos hp]
  rw [he]; simpa only [abs_sin_mean] using h R hR

-- Jiří Lebl, Basic Analysis I, v6.3, §5.5, Exercise 5.5.4, p. 224 (see Example 5.5.12, p. 220).
-- As the printed hint suggests, divergence on the positive side suffices: the other side
-- contributes a nonnegative amount. The two truncation endpoints can go to infinity independently.
example : Tendsto (fun p : ℝ × ℝ => ∫ t in -p.1..p.2, |sinc t|) (atTop ×ˢ atTop) atTop := by
  obtain ⟨C, B, hB, h⟩ := abs_sinc_drift
  have hd : Tendsto (fun R : ℝ => (2 / π) * log R + (C - B)) atTop atTop :=
    (tendsto_log_atTop.const_mul_atTop (by positivity : 0 < 2 / π)).atTop_add tendsto_const_nhds
  apply tendsto_atTop_mono' _ _ (hd.comp tendsto_snd)
  filter_upwards [tendsto_fst.eventually (eventually_ge_atTop (0 : ℝ)),
    tendsto_snd.eventually (eventually_ge_atTop (1 : ℝ))] with p hl hr
  have hi := continuous_sinc.abs.intervalIntegrable (μ := volume)
  have he := integral_add_adjacent_intervals (hi (-p.1) 1) (hi 1 p.2)
  have hn : 0 ≤ ∫ t in -p.1..1, |sinc t| := integral_nonneg (by linarith) (fun t _ => abs_nonneg _)
  have hbound := (abs_le.mp (h p.2 hr)).1
  have hb' : B / p.2 ≤ B := div_le_self hB hr
  change (2 / π) * log p.2 + (C - B) ≤ _; linarith

-- Signed sine has zero mean, whereas |sin| has positive mean; no subtraction other than 2/π
-- can give a finite limiting absolute-sine remainder.
example (d : ℝ) : (∃ L : ℝ, Tendsto (fun R : ℝ =>
    (∫ t in (1 : ℝ)..R, |sin t| / t) - d * log R) atTop (𝓝 L)) ↔ d = 2 / π := by
  simpa only [abs_sin_mean] using
    abs_sin_period.exists_limit_sub_log_iff pi_pos continuous_sin.abs d

example : ∃ L : ℝ, Tendsto (fun R : ℝ => ∫ t in (1 : ℝ)..R, sin t / t) atTop (𝓝 L) := by
  have he := (sin_periodic.exists_limit_sub_log_iff (by positivity) continuous_sin 0).mpr (by
    rw [integral_sin, cos_two_pi, cos_zero]; ring)
  simpa using he
