/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import MathlibExt.Analysis.Series.BinomialAbsoluteTails
import Mathlib.Analysis.Analytic.Binomial
import Mathlib.Tactic.NormNum

-- For 0<a≤1 the constant term and the positive-degree absolute tail each contribute one.
example {a : ℝ} (ha : 0 < a) (h₁ : a ≤ 1) : HasSum (fun n : ℕ => |Ring.choose a n|) 2 := by
  have ht := Real.hasSum_abs_choose_tail (N := 1) ha (by simpa using h₁)
  have h := (hasSum_nat_add_iff (f := fun n : ℕ => |Ring.choose a n|) 1).mp ht
  simpa [Ring.choose_one_right, Ring.choose_zero_right, abs_of_pos ha, ha.ne', one_add_one_eq_two]
    using h

-- Starting past the degree of a polynomial gives a genuine zero tail in the same formula.
example : HasSum (fun k : ℕ => |Ring.choose (2 : ℝ) (k + 3)|) 0 := by
  have h := Real.hasSum_abs_choose_tail (a := 2) (N := 3) (by norm_num) (by norm_num)
  have hc : Ring.choose (2 : ℝ) 3 = 0 := by
    simpa using (Ring.choose_natCast (R := ℝ) 2 3)
  simpa [hc] using h

-- The square-root coefficients are absolutely summable even at i. The reciprocal square-root
-- coefficients are not; no assertion about ordinary conditional convergence follows.
example : Summable (fun n : ℕ => ‖((Ring.choose (1 / 2 : ℝ) n : ℝ) : ℂ) * Complex.I ^ n‖) ∧
    ¬ Summable (fun n : ℕ => ‖((Ring.choose (-(1 / 2) : ℝ) n : ℝ) : ℂ) * Complex.I ^ n‖) := by
  exact ⟨(Real.summable_norm_choose_mul_pow_iff Complex.norm_I _).mpr (by norm_num),
    fun h => (by norm_num : ¬ (0 : ℝ) ≤ -(1 / 2))
      ((Real.summable_norm_choose_mul_pow_iff Complex.norm_I _).mp h)⟩

-- The exercise's two radius cases hold over ℂ. Reuse Mathlib rather than count them as new.
example (a : ℂ) (k : ℕ) : (binomialSeries ℂ (k : ℂ)).radius = ⊤ ∧
    ((∀ n : ℕ, a ≠ n) → (binomialSeries ℂ a).radius = 1) :=
  ⟨binomialSeries_radius_eq_top_of_nat, binomialSeries_radius_eq_one⟩

example (a z : ℂ) (hz : ‖z‖ < 1) :
    HasSum (fun n : ℕ => Ring.choose a n * z ^ n) ((1 + z) ^ a) := by
  have h := (Complex.one_add_cpow_hasFPowerSeriesOnBall_zero (a := a)).hasSum (y := z)
    (by rw [Metric.mem_eball, edist_dist, dist_zero_right, ENNReal.ofReal_lt_one]; exact hz)
  simpa [binomialSeries, FormalMultilinearSeries.coeff_ofScalars, mul_comm] using h
