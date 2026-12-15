/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Probability.Distributions.HypoexponentialLaplace
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Tactic.NormNum

/-!
# Tests for the Laplace transform of an exponential variable damped at a hypoexponential time

The Euler integral at `s = 1` is `log (1 + θ) / θ`, it is `1` at `z = 0`, it matches Mathlib's
hypergeometric series inside the unit disc, and the Laplace transform for one exponential phase
damped at its own rate is `log (1 + θ) / θ`.
-/

@[expose] public section

open MeasureTheory ProbabilityTheory Finset Real

namespace MathlibExtTest.Probability.Distributions.HypoexponentialLaplace

/-- `₂F₁(1, 1; 2; -θ) = log (1 + θ) / θ` for `θ > 0`, from the Euler integral. -/
lemma euler2F1One_one_neg {θ : ℝ} (hθ : 0 < θ) : euler2F1One 1 (-θ) = log (1 + θ) / θ := by
  have hderiv : ∀ x ∈ Set.uIcc (0 : ℝ) 1, HasDerivAt (fun x ↦ log (1 + θ * x) / θ)
      (x ^ ((1 : ℝ) - 1) / (1 - -θ * x)) x := by
    intro x hx
    rw [Set.uIcc_of_le zero_le_one] at hx
    have hpos : 0 < 1 + θ * x := by nlinarith [hx.1]
    have h := ((((hasDerivAt_id x).const_mul θ).const_add 1).log hpos.ne').div_const θ
    convert h using 1
    · rfl
    · have hne : 1 + θ * x ≠ 0 := hpos.ne'
      have hθ' : θ ≠ 0 := hθ.ne'
      rw [sub_self, rpow_zero, neg_mul, sub_neg_eq_add]
      simp only [id]
      field_simp
  rw [euler2F1One, intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv]
  · simp
  · refine (continuousOn_of_forall_continuousAt fun x hx ↦ ?_).intervalIntegrable
    rw [Set.uIcc_of_le zero_le_one] at hx
    have hpos : 1 - -θ * x ≠ 0 := by nlinarith [hx.1]
    simp only [sub_self, rpow_zero]
    exact continuousAt_const.div (by fun_prop) hpos

/-- At `z = 0` the Euler integral is `1` for every `s > 0`. -/
example {s : ℝ} (hs : 0 < s) : euler2F1One s 0 = 1 := by
  have := hs.ne'
  rw [euler2F1One]
  simp only [zero_mul, sub_zero, div_one]
  rw [integral_rpow (Or.inl (by linarith)), one_rpow, zero_rpow (by linarith), sub_zero,
    sub_add_cancel, mul_one_div_cancel this]

/-- Inside the unit disc the Euler integral is Mathlib's `₂F₁(1, 1; 2; -θ)`, so the latter is
`log (1 + θ) / θ` for `0 < θ < 1`. -/
example {θ : ℝ} (hθ : 0 < θ) (hθ1 : θ < 1) :
    ordinaryHypergeometric (1 : ℝ) 1 2 (-θ) = log (1 + θ) / θ := by
  have h := euler2F1One_eq_ordinaryHypergeometric (s := 1) (z := -θ) one_pos
    (by rw [abs_neg, abs_of_pos hθ]; exact hθ1)
  norm_num at h
  rw [← h, euler2F1One_one_neg hθ]

/-- **The Laplace transform at `λ = u_0`.** For one exponential phase of rate `u_0 > 0` damped at
its own rate (`n = 1`, `r = u_0`), `E[e^{-θ V e^{-u_0 τ}}] = ₂F₁(1, 1; 2; -θ) = log (1 + θ) / θ`
for every `θ > 0`. -/
example {Ω : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω} [IsProbabilityMeasure P]
    {V τ : Ω → ℝ} {u : ℕ → ℝ} (hu : 0 < u 0) (hV : HasLaw V (expMeasure 1) P)
    (hτ : HasLaw τ (hypoexpMeasure u 1) P) (hVτ : IndepFun V τ P) {θ : ℝ} (hθ : 0 < θ) :
    ∫ ω, exp (-(θ * (V ω * exp (-(u 0 * τ ω))))) ∂P = log (1 + θ) / θ := by
  rw [integral_exp_neg_mul_mul_exp_neg_mul (n := 1) (fun i hi ↦ by
      obtain rfl : i = 0 := by omega
      exact hu) (by simp) hV hτ hVτ hu hθ.le]
  simp [hypoexpCoeff, div_self hu.ne', euler2F1One_one_neg hθ]

end MathlibExtTest.Probability.Distributions.HypoexponentialLaplace
