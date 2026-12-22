/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Analysis.Analytic.BoundedTaylorDerivatives
import Mathlib.Analysis.SpecialFunctions.ExpDeriv

/-! # Geometric growth, bounded derivatives, and agreement only near the center -/

open Filter Set Topology Real FormalMultilinearSeries

namespace BoundedTaylorDerivativesTest

-- Derivatives of exp(2x) at zero grow like 2ⁿ rather than being bounded independently of n.
example : (ofScalars ℝ (fun n ↦ iteratedDeriv n (fun x : ℝ ↦ exp (2 * x)) 0 / n.factorial)).radius
    = ⊤ := by
  have hf : AnalyticAt ℝ (fun x : ℝ ↦ exp (2 * x)) 0 := (analyticAt_const.mul analyticAt_id).rexp
  apply radius_eq_top_of_geometric_derivative_bound (M := 1) (A := 2) hf.hasFPowerSeriesAt
  intro n
  simp [iteratedDeriv_exp_const_mul]

-- The Taylor coefficients of exp itself give absolute convergence even at a negative argument.
example : Summable (fun n : ℕ ↦ ‖(-4 : ℝ) ^ n * (1 / n.factorial)‖) := by
  have hd (n : ℕ) : iteratedDeriv n exp 0 = 1 := by
    simp [iteratedDeriv_eq_iterate, iter_deriv_exp]
  have hb (n : ℕ) : ‖iteratedDeriv n exp 0‖ ≤ 1 := by rw [hd]; norm_num
  have ht := (taylor_absolutely_summable_of_bounded_derivatives
    (analyticAt_rexp (x := 0)).hasFPowerSeriesAt hb).2 (-4)
  simpa only [coeff_ofScalars, hd, smul_eq_mul] using ht

-- A function can equal the zero germ and still be nonzero outside that neighborhood.
private noncomputable def spike (x : ℝ) : ℝ := if x = 2 then 1 else 0

example : ∃ g : ℝ → ℝ, spike =ᶠ[𝓝 0] g ∧ g 2 ≠ spike 2 := by
  have he : spike =ᶠ[𝓝 0] fun _ ↦ (0 : ℝ) := by
    filter_upwards [eventually_ne_nhds (show (0 : ℝ) ≠ 2 by norm_num)] with x hx
    simp [spike, hx]
  have hs := (hasFPowerSeriesAt_const (𝕜 := ℝ) (e := (0 : ℝ)) (c := (0 : ℝ))).congr he.symm
  have hb (n : ℕ) : ‖iteratedDeriv n spike 0‖ ≤ (0 : ℝ) * 1 ^ n := by
    simp [he.iteratedDeriv_eq n]
  obtain ⟨g, hg, hlocal⟩ := exists_global_taylor_sum_of_geometric_derivative_bound hs hb
  have hzero := hg.unique (hasFPowerSeriesOnBall_const (c := (0 : ℝ)))
  have hg₂ : g 2 = 0 := hzero (by simp : (2 : ℝ) ∈ Metric.eball (0 : ℝ) ⊤)
  exact ⟨g, hlocal, by simp [hg₂, spike]⟩

-- A genuinely nonreal increment tests convergence of the complex Taylor series, not its
-- restriction to the real axis.
example : Summable (fun n : ℕ ↦ Complex.I ^ n * (1 / (n.factorial : ℂ))) := by
  have hd (n : ℕ) : iteratedDeriv n Complex.exp 0 = 1 := by
    simp [iteratedDeriv_eq_iterate, Complex.iter_deriv_exp]
  have hb (n : ℕ) : ‖iteratedDeriv n Complex.exp 0‖ ≤ 1 := by rw [hd]; norm_num
  have ht := (Complex.taylor_summable_of_bounded_derivatives
    (analyticAt_cexp (z := 0)).hasFPowerSeriesAt hb).2 Complex.I
  simpa only [coeff_ofScalars, hd] using ht

end BoundedTaylorDerivativesTest
