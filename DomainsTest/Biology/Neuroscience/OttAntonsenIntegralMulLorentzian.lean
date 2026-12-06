/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import Domains.Biology.Neuroscience.OttAntonsenIntegralMulLorentzian
import Mathlib.Analysis.SpecialFunctions.ExpDeriv

namespace DomainsTest.Biology.Neuroscience.OttAntonsenIntegralMulLorentzian

open Complex MeasureTheory ProbabilityTheory
open WantedExt.Biology.Neuroscience.OttAntonsenWanted (integral_mul_lorentzian)
open scoped NNReal

-- Constant `β = 1` at `ω₀ = 0`, `Δ = 1`: the Cauchy density integrates to `1`.
example : ∫ ω : ℝ, (cauchyPDFReal 0 1 ω : ℂ) = 1 := by
  have hβ1 : ∀ w : ℂ, w.im ≤ 0 → ‖(1 : ℂ)‖ ≤ 1 := fun w _ => by simp
  have hβc : ContinuousOn (fun _ : ℂ => (1 : ℂ)) {w | w.im ≤ 0} := continuousOn_const
  have hβd : DifferentiableOn ℂ (fun _ : ℂ => (1 : ℂ)) {w | w.im < 0} :=
    differentiableOn_const 1
  have h := integral_mul_lorentzian 0 1 zero_lt_one (fun _ : ℂ => (1 : ℂ))
    hβ1 hβc hβd
  simpa using h

-- `β w = exp (-I * w)` at `ω₀ = 0`, `Δ = 1`: evaluation at `-I` gives `exp (-1)`.
example : ∫ ω : ℝ, Complex.exp (-I * ω) * (cauchyPDFReal 0 1 ω : ℂ)
    = Complex.exp (-1) := by
  have hβ1 : ∀ w : ℂ, w.im ≤ 0 → ‖Complex.exp (-I * w)‖ ≤ 1 := by
    intro w hw
    rw [Complex.norm_exp]
    have hre : (-I * w).re = w.im := by
      rw [Complex.mul_re]
      simp
    rw [hre, Real.exp_le_one_iff]
    exact hw
  have hβc : ContinuousOn (fun w : ℂ => Complex.exp (-I * w)) {w | w.im ≤ 0} :=
    (Complex.continuous_exp.comp (continuous_const.mul continuous_id)).continuousOn
  have hβd : DifferentiableOn ℂ (fun w : ℂ => Complex.exp (-I * w)) {w | w.im < 0} :=
    ((differentiable_const (-I)).mul differentiable_id).cexp.differentiableOn
  have h := integral_mul_lorentzian 0 1 zero_lt_one
    (fun w : ℂ => Complex.exp (-I * w)) hβ1 hβc hβd
  have hrhs : -I * (↑(0 : ℝ) - ↑((1 : ℝ≥0) : ℝ) * I) = (-1 : ℂ) := by
    simp only [Complex.ofReal_zero, NNReal.coe_one, Complex.ofReal_one]
    have hI : I * I = (-1 : ℂ) := Complex.I_mul_I
    linear_combination hI
  refine h.trans ?_
  rw [hrhs]

end DomainsTest.Biology.Neuroscience.OttAntonsenIntegralMulLorentzian
