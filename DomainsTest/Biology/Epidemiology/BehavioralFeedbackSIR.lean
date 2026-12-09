/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import Domains.Biology.Epidemiology.BehavioralFeedbackSIR.InvariantAndPeak
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.NormNum

/-! # Regressions for the behavioral-feedback SIR model -/

set_option autoImplicit false

namespace Domains.Biology.Epidemiology.BehavioralFeedbackSIR.Tests

open Set Real

/-! ### The Kermack–McKendrick case: `a = 0` and a constant rate `b ≡ β`

The integrating exponent vanishes, `ψ` is the classical invariant `x + y - (γ / β) log x` up to
the additive constant `-1`, and the peak map gives the classical peak prevalence. -/

example (b : ℝ → ℝ) (γ x : ℝ) : integratingExponent b 0 γ x = 0 := by
  simp [integratingExponent]

theorem invariant_const {β γ x : ℝ} (hβ : β ≠ 0) (hx : 0 < x) (y : ℝ) :
    invariant (fun _ => β) 0 γ x y = x + y - 1 - γ / β * log x := by
  have hint : IntervalIntegrable (fun s : ℝ => s⁻¹) MeasureTheory.volume 1 x := by
    refine ContinuousOn.intervalIntegrable (continuousOn_inv₀.mono fun s hs => ?_)
    rcases le_total 1 x with h | h
    · rw [uIcc_of_le h] at hs
      exact (zero_lt_one.trans_le hs.1).ne'
    · rw [uIcc_of_ge h] at hs
      exact (hx.trans_le hs.1).ne'
  have hfun : (fun s => exp (-integratingExponent (fun _ => β) 0 γ s) * (-1 + γ / (s * β))) =
      fun s => -1 + γ / β * s⁻¹ := by
    funext s
    simp only [integratingExponent, mul_zero, zero_div, intervalIntegral.integral_zero,
      neg_zero, exp_zero, one_mul]
    field_simp
  simp only [invariant, hfun]
  rw [intervalIntegral.integral_add intervalIntegrable_const (hint.const_mul _),
    intervalIntegral.integral_const_mul, integral_inv_of_pos one_pos hx, div_one]
  simp [integratingExponent]
  ring

theorem susceptibleAtThreshold_const {β γ : ℝ} (hγ : 0 < γ) (hγβ : γ ≤ β) (y : ℝ) :
    susceptibleAtThreshold (fun _ => β) 0 γ y = γ / β := by
  have hβ : 0 < β := hγ.trans_le hγβ
  refine susceptibleAtThreshold_eq (fun _ _ => hβ) (differentiableOn_const β)
    (monotoneOn_const) ⟨(div_pos hγ hβ).le, (div_le_one hβ).2 hγβ⟩ ?_
  field_simp
  ring

-- The classical peak: `φ(y) = ψ(γ / β, y) = γ / β + y - 1 - (γ / β) log (γ / β)`.
example {β γ : ℝ} (hγ : 0 < γ) (hγβ : γ ≤ β) (y : ℝ) :
    peakMap (fun _ => β) 0 γ y = γ / β + y - 1 - γ / β * log (γ / β) := by
  have hβ : 0 < β := hγ.trans_le hγβ
  rw [peakMap, susceptibleAtThreshold_const hγ hγβ, invariant_const hβ.ne' (div_pos hγ hβ)]

example (b : ℝ → ℝ) (γ : ℝ) : peakBound b 0 γ = 1 := by simp [peakBound]

example (b : ℝ → ℝ) (γ x y : ℝ) :
    reproductionNumber b 0 γ x y = x * b x / γ := by simp [reproductionNumber]

/-! ### The hypotheses can hold

A constant positive rate, and a strictly increasing one, satisfy the hypotheses of
`invariant_of_motion_and_peak`, so its conclusions are not vacuous. -/

example : ∃ x y z : ℝ → ℝ, IsSolution (fun _ => (2 : ℝ)) 0 1 x y z ∧ x 0 = 1 / 2 ∧
    y 0 = 1 / 4 ∧ z 0 = 1 / 4 :=
  (invariant_of_motion_and_peak (b := fun _ => (2 : ℝ)) (a := 0) (γ := 1) le_rfl one_pos
    (fun _ _ => two_pos) (differentiableOn_const 2) monotoneOn_const).2.2.1 _ _ _
    (by norm_num) (by norm_num) (by norm_num) (by norm_num)

example : ∃ x y z : ℝ → ℝ, IsSolution (fun x => 1 + x) 1 1 x y z ∧ x 0 = 1 / 2 ∧
    y 0 = 1 / 4 ∧ z 0 = 1 / 4 :=
  (invariant_of_motion_and_peak (b := fun x => 1 + x) (a := 1) (γ := 1) zero_le_one one_pos
    (fun x hx => by linarith [hx.1])
    ((differentiable_const 1).add differentiable_id).differentiableOn
    (fun x _ y _ hxy => by linarith)).2.2.1 _ _ _
    (by norm_num) (by norm_num) (by norm_num) (by norm_num)

/-! ### The capacity constraint

With `b ≡ 2`, `a = 0`, `γ = 1/2` and the capacity `ȳ = 1/4`: `R(3/4, 1/4) = 3 > 1`,
`x̄ = 1/4`, and the state `(3/4, 1/4)` lies in `D⁺_ȳ`, since
`ψ(3/4, 1/4) = (1/4) log (4/3) > 0 > -1/2 + (1/4) log 4 = ψ(1/4, 1/4)`. -/

example : reproductionNumber (fun _ => (2 : ℝ)) 0 (1 / 2) (1 - 1 / 4) (1 / 4) = 3 := by
  norm_num [reproductionNumber]

example : susceptibleAtThreshold (fun _ => (2 : ℝ)) 0 (1 / 2) (1 / 4) = 1 / 4 := by
  rw [susceptibleAtThreshold_const (by norm_num) (by norm_num)]
  norm_num

example : ((3 : ℝ) / 4, (1 : ℝ) / 4) ∈ unsafeRegion (fun _ => (2 : ℝ)) 0 (1 / 2) (1 / 4) := by
  refine ⟨⟨by norm_num, by norm_num, by norm_num, by norm_num⟩, ?_⟩
  rintro ⟨-, h⟩
  simp only at h
  rw [susceptibleAtThreshold_const (by norm_num) (by norm_num),
    invariant_const (by norm_num) (by norm_num), invariant_const (by norm_num) (by norm_num)] at h
  rcases h with h | h | h
  · norm_num [reproductionNumber] at h
  · norm_num at h
  · -- `log (3/4) < 0` and `log (1/4) = -log 4 > -2`.
    have h1 : log (3 / 4 : ℝ) < 0 := log_neg (by norm_num) (by norm_num)
    have h2 : log (4 : ℝ) < 2 := by
      rw [log_lt_iff_lt_exp (by norm_num)]
      have := Real.add_one_lt_exp (show (1 : ℝ) ≠ 0 by norm_num)
      have h4 : (2 : ℝ) * 2 < exp 1 * exp 1 := by nlinarith
      rw [← exp_add] at h4
      norm_num at h4 ⊢
      linarith
    have h3 : log ((1 : ℝ) / 4) = -log 4 := by rw [one_div, log_inv]
    norm_num at h h3 ⊢
    rw [h3] at h
    nlinarith

-- The policy applies no control off `y = ȳ` and at `x ≤ x̄`, and `ρ(x, ȳ)` on `y = ȳ`, `x > x̄`.
-- At `x ≤ x̄` on `y = ȳ`, where the page's rule `u = ρ(x, ȳ)` and the source's (33)–(34) differ,
-- `ρ(x, ȳ)` is negative: with `b ≡ 2`, `a = 0`, `γ = 1/2`, `ȳ = 1/4` and `x = 1/8 < x̄ = 1/4`,
-- the policy is `0` and `ρ(1/8, 1/4) = -1`.
example : capacityFeedback (fun _ => (2 : ℝ)) 0 (1 / 2) (1 / 4) (1 / 8) (1 / 4) = 0 := by
  refine IsControlledSolution.capacityFeedback_of_le ?_
  rw [susceptibleAtThreshold_const (by norm_num) (by norm_num)]
  norm_num

example : rho (fun _ => (2 : ℝ)) 0 (1 / 2) (1 / 8) (1 / 4) = -1 := by
  norm_num [rho, reproductionNumber]

example (b : ℝ → ℝ) (a γ ybar x y : ℝ) (hy : y ≠ ybar) : capacityFeedback b a γ ybar x y = 0 := by
  simp [capacityFeedback, hy]

example (b : ℝ → ℝ) (a γ ybar x : ℝ) (hx : susceptibleAtThreshold b a γ ybar < x) :
    capacityFeedback b a γ ybar x ybar = rho b a γ x ybar := by
  simp [capacityFeedback, hx]

end Domains.Biology.Epidemiology.BehavioralFeedbackSIR.Tests
