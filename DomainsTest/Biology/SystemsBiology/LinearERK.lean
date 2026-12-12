/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import Domains.Biology.SystemsBiology.LinearERK.Identifiability
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-! # Exact fixtures for the linear ERK coefficients and prediction map -/

open Domains.Biology.SystemsBiology.LinearERK

-- Unequal effective rates and nontrivial processivity distinguish both microscopic denominators.
example : reducedParameters 2 3 5 7 11 13 17 = ⟨5 / 2, 143 / 15, 13 / 30⟩ := by
  norm_num [reducedParameters]

-- The incoming coefficient tracks the *nonprocessive* fraction of the first rate.
example : coefficients ⟨4, 7, 1 / 4⟩ = (4, 7, 3) ∧
    fromCoefficients (4, 7, 3) = ⟨4, 7, 1 / 4⟩ := by
  norm_num [coefficients, fromCoefficients, influx]

-- The known initial observation carries no information about these rates or processivity.
example : observe ⟨2, 1, 1 / 3⟩ 0 = (5, 0, 0) := by
  simp [observe, initial_values]

-- The initial derivatives distinguish the competing routes from the unmodified form.
example : deriv (s₀ ⟨12, 7, 1 / 3⟩) 0 = -60 ∧
    deriv (s₁ ⟨12, 7, 1 / 3⟩) 0 = 40 ∧ deriv (s₂ ⟨12, 7, 1 / 3⟩) 0 = 20 := by
  rw [(hasDerivAt_s₀ _ _).deriv, (hasDerivAt_s₁ _ _).deriv, (hasDerivAt_s₂ _ _).deriv]
  simp only [(initial_values _).1, (initial_values _).2.1]
  norm_num [influx]

private theorem exp_two_log_two : Real.exp (2 * Real.log 2) = 4 := by
  rw [show (2 : ℝ) = ((2 : ℕ) : ℝ) by rfl, Real.exp_nat_mul]
  norm_num [Real.exp_log (by norm_num : (0 : ℝ) < 2)]

-- The prediction keeps the three species in their physical order at a nonzero time.
example : prediction (fun (_ : Unit) => Real.log 2) ⟨2, 1, 3 / 4⟩ () =
    (5 / 4, 5 / 8, 25 / 8) := by
  have he : Real.exp (-(2 * Real.log 2)) = 1 / 4 := by
    rw [Real.exp_neg, exp_two_log_two]
    norm_num
  have hk : kernel 1 (Real.log 2) = 1 := by
    norm_num [kernel, Real.exp_log (by norm_num : (0 : ℝ) < 2)]
  norm_num [prediction, observe, s₂, s₁, s₀, influx, he, hk]

-- Equal rates use `t`; for gap two at the same time the kernel is instead `3/2`.
example : kernel 0 (Real.log 2) = Real.log 2 ∧ kernel 2 (Real.log 2) = 3 / 2 := by
  norm_num [kernel, exp_two_log_two]

-- At one positive time the whole observation can coincide for distinct admissible parameters.
-- The known initial values are the same too, so counting time zero as a measurement cannot help.
example : ∃ P Q : Parameters, Admissible P ∧ Admissible Q ∧ P ≠ Q ∧
    observe P (Real.log 2) = observe Q (Real.log 2) := by
  refine ⟨⟨4, 3, 1 / 4⟩, ⟨4, 2, 1 / 2⟩, ?_, ?_, ?_, ?_⟩
  · norm_num [Admissible]
  · norm_num [Admissible]
  · intro h
    have he := congrArg Parameters.k₂ h
    norm_num at he
  · have h₁ : kernel 1 (Real.log 2) = 1 := by
      norm_num [kernel, Real.exp_log (by norm_num : (0 : ℝ) < 2)]
    have h₂ : kernel 2 (Real.log 2) = 3 / 2 := by norm_num [kernel, exp_two_log_two]
    norm_num [observe, s₂, s₁, s₀, influx, h₁, h₂]
    ring

private noncomputable def difference (t : ℝ) : ℝ := kernel 3 t - 4 * kernel 1 t

-- The gaps 3 and 1 arise from common first rate 5 and second rates 2 and 4.
-- The true log(4) divisor is the gap difference 2, not the second gap 1.
example : deriv difference (Real.log 2) = 0 ∧ deriv difference (Real.log 4) = 48 := by
  have h (t : ℝ) : deriv difference t = Real.exp (3 * t) - 4 * Real.exp (1 * t) :=
    ((hasDerivAt_kernel 3 t).sub ((hasDerivAt_kernel 1 t).const_mul 4)).deriv
  rw [h, h]
  simp only [one_mul, show (3 : ℝ) = ((3 : ℕ) : ℝ) by rfl, Real.exp_nat_mul]
  norm_num [Real.exp_log (by norm_num : (0 : ℝ) < 2), Real.exp_log (by norm_num : (0 : ℝ) < 4)]

-- This invokes the stronger two-time theorem on a repeated-rate parameter against a rival.
example {Q : Parameters} (h₁ : observe ⟨3, 3, 0⟩ 1 = observe Q 1)
    (h₂ : observe ⟨3, 3, 0⟩ 2 = observe Q 2) : Q = ⟨3, 3, 0⟩ := by
  symm
  exact eq_of_two_observations (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num [influx]) h₁ h₂

-- A zero second rate remains identifiable from two samples when the influx is nonzero.
example {Q : Parameters} (h₁ : observe ⟨3, 0, 0⟩ 1 = observe Q 1)
    (h₂ : observe ⟨3, 0, 0⟩ 2 = observe Q 2) : Q = ⟨3, 0, 0⟩ := by
  symm
  exact eq_of_two_observations (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num [influx]) h₁ h₂

-- By contrast, zero first rate leaves a flat observation and full processivity hides k₂.
example (t : ℝ) : observe ⟨0, 2, 1 / 4⟩ t = (5, 0, 0) ∧
    observe ⟨3, 1, 1⟩ t = observe ⟨3, 2, 1⟩ t :=
  ⟨observe_first_rate_zero _ _ _, observe_processivity_one _ _ _ _⟩
