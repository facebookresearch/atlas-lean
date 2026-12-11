/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import PhyslibExt.CondensedMatter.IsingModel.Onsager.FreeEnergy
public import Mathlib.Analysis.Analytic.Basic
import PhyslibExt.CondensedMatter.IsingModel.Onsager.CriticalSecondDifference
import PhyslibExt.CondensedMatter.IsingModel.Onsager.CriticalKernelLowerBound
import MathlibExt.Analysis.Analytic.SymmetricSecondDifference
import Mathlib.Analysis.Complex.ExponentialBounds

/-!

# Non-analyticity of Onsager's pressure at the critical point

Onsager's pressure `log 2 + (1 / 8π²) ∫∫ log (cosh² 2β - sinh 2β (cos k₁ + cos k₂))` is not real
analytic at the critical point `β_c = ½ log (1 + √2)`.

## i. Overview

A function analytic at `β_c` has symmetric second differences `f (β_c + t) + f (β_c - t) - 2 f β_c`
of order `t²`. For Onsager's integral, the second difference at `β_c` is at least
`log (1 - sinh² 2t) / 2 + (1 / 8π²) ∫∫ 2t² / (2 - cos k₁ - cos k₂ + 2t²)`, and the double
integral is at least `t² (log π - log (2t²) / 2)`. So the second difference divided by `t²` tends
to `+∞` as `t → 0⁺`, which rules out analyticity: for small `t > 0` the second difference is at
least `t² ((log π - log 2 / 2 - log t) / 8π² - 36)`.

## ii. Key results

- `ons_freeEnergyIntegral_not_analyticAt` : Onsager's integral is not analytic at `β_c`
- `ons_pressure_not_analyticAt` : Onsager's pressure is not analytic at `β_c`

## iii. Table of contents

- A. Elementary bounds
- B. Non-analyticity

## iv. References

- L. Onsager, *Crystal statistics. I. A two-dimensional model with an order-disorder transition*,
  Phys. Rev. 65 (1944) 117-149
- B. M. McCoy and T. T. Wu, *The Two-Dimensional Ising Model*, Harvard University Press (1973)

-/

@[expose] public section

open scoped Real Topology

namespace StatMech.Onsager

open Filter

/-! ## A. Elementary bounds -/

/-- `sinh y ≤ y exp y` for `y ≥ 0`. -/
private lemma sinh_le_mul_exp {y : ℝ} (hy : 0 ≤ y) : Real.sinh y ≤ y * Real.exp y := by
  have h1 := Real.add_one_le_exp (-(2 * y))
  have hpos := Real.exp_pos (2 * y)
  have he2 : Real.exp (-(2 * y)) * Real.exp (2 * y) = 1 := by
    rw [← Real.exp_add]; simp
  have he : Real.exp (-y) * Real.exp (2 * y) = Real.exp y := by
    rw [← Real.exp_add]; ring_nf
  have key : Real.exp (2 * y) - 1 ≤ 2 * y * Real.exp (2 * y) := by
    nlinarith [mul_nonneg (sub_nonneg.2 h1) hpos.le]
  have hneg := Real.exp_pos (-y)
  rw [Real.sinh_eq]
  nlinarith [mul_le_mul_of_nonneg_left key hneg.le]

/-- `sinh² 2t ≤ 36 t²` for `0 ≤ t ≤ 1/2`. -/
private lemma sinh_two_mul_sq_le {t : ℝ} (ht : 0 ≤ t) (ht1 : t ≤ 1 / 2) :
    Real.sinh (2 * t) ^ 2 ≤ 36 * t ^ 2 := by
  have h0 : 0 ≤ Real.sinh (2 * t) := Real.sinh_nonneg_iff.2 (by linarith)
  have h1 := sinh_le_mul_exp (y := 2 * t) (by linarith)
  have he : Real.exp (2 * t) ≤ 3 := by
    calc Real.exp (2 * t) ≤ Real.exp 1 := Real.exp_le_exp.2 (by linarith)
      _ ≤ 3 := Real.exp_one_lt_three.le
  have h2 : Real.sinh (2 * t) ≤ 6 * t := by nlinarith
  nlinarith

/-- `-2x ≤ log (1 - x)` for `0 ≤ x ≤ 1/2`. -/
private lemma neg_two_mul_le_log_one_sub {x : ℝ} (hx : 0 ≤ x) (hx1 : x ≤ 1 / 2) :
    -(2 * x) ≤ Real.log (1 - x) := by
  have hpos : 0 < 1 - x := by linarith
  have h := Real.one_sub_inv_le_log_of_pos hpos
  have hinv : (1 - x)⁻¹ ≤ 1 + 2 * x := by
    rw [inv_le_iff_one_le_mul₀ hpos]; nlinarith
  linarith

/-! ## B. Non-analyticity -/

/-- **Non-analyticity of Onsager's integral.** `ons_freeEnergyIntegral` is not real analytic at
the critical point $\beta_c = \frac{1}{2} \log (1 + \sqrt{2})$. -/
lemma ons_freeEnergyIntegral_not_analyticAt : ¬ AnalyticAt ℝ ons_freeEnergyIntegral ons_betaC := by
  intro hA
  obtain ⟨c, hc⟩ := hA.isBigO_symmetricSecondDifference.bound
  have hc' := hc.filter_mono (nhdsWithin_le_nhds (s := Set.Ioi (0 : ℝ)))
  set K : ℝ := 1 / (8 * π ^ 2) with hK
  have hKpos : 0 < K := by positivity
  have hlog : Tendsto (fun t : ℝ => K * (Real.log π - Real.log 2 / 2 - Real.log t) - 36)
      (𝓝[>] 0) atTop := by
    have h2 : Tendsto (fun t : ℝ => -Real.log t) (𝓝[>] 0) atTop :=
      tendsto_neg_atBot_atTop.comp Real.tendsto_log_nhdsGT_zero
    have h3 := tendsto_atTop_add_const_right _ (K * (Real.log π - Real.log 2 / 2) - 36)
      (h2.const_mul_atTop hKpos)
    refine h3.congr fun t => ?_
    ring
  obtain ⟨t, hht, hct, hD, ht⟩ := ((hlog.eventually_gt_atTop c).and (hc'.and
    (ons_freeEnergyIntegral_secondDifference_ge.and
      (Ioo_mem_nhdsGT (show (0 : ℝ) < 1 / 12 by norm_num))))).exists
  obtain ⟨ht0, ht1⟩ := ht
  have ht2 : 0 < t ^ 2 := by positivity
  have hC := ons_criticalKernel_integral_ge (2 * t ^ 2) (by positivity) (by nlinarith)
  have hlog2 : Real.log (2 * t ^ 2) = Real.log 2 + 2 * Real.log t := by
    rw [Real.log_mul two_ne_zero ht2.ne', Real.log_pow]; push_cast; ring
  rw [hlog2] at hC
  have hsinh := sinh_two_mul_sq_le ht0.le (by linarith)
  have hL := neg_two_mul_le_log_one_sub (x := Real.sinh (2 * t) ^ 2) (by positivity)
    (by nlinarith)
  have hKC := mul_le_mul_of_nonneg_left hC hKpos.le
  have hN : ons_freeEnergyIntegral (ons_betaC + t) + ons_freeEnergyIntegral (ons_betaC - t) -
      2 * ons_freeEnergyIntegral ons_betaC ≤ c * t ^ 2 := by
    have := hct
    rw [smul_eq_mul, Real.norm_eq_abs, Real.norm_eq_abs, abs_of_pos ht2] at this
    exact (le_abs_self _).trans this
  have hlt := mul_lt_mul_of_pos_left hht ht2
  nlinarith

/-- **Non-analyticity of Onsager's pressure.** Onsager's pressure `ons_pressure` is not real
analytic at the critical point $\beta_c = \frac{1}{2} \log (1 + \sqrt{2})$.

Source: L. Onsager, *Crystal statistics. I. A two-dimensional model with an order-disorder
transition*, Phys. Rev. 65 (1944) 117–149. -/
theorem ons_pressure_not_analyticAt : ¬ AnalyticAt ℝ ons_pressure ons_betaC := by
  intro h
  apply ons_freeEnergyIntegral_not_analyticAt
  have : ons_freeEnergyIntegral = fun β => ons_pressure β - Real.log 2 := by
    funext β; simp [ons_pressure]
  rw [this]
  exact h.sub analyticAt_const

end StatMech.Onsager
