/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Probability.Reliability.HazardRate
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

/-! Tests of the survival function of a lifetime with a given hazard rate: an exponential lifetime
built from a constant hazard rate, the degenerate interval `b = T`, and a negative hazard rate,
which no random variable has. -/

open MeasureTheory ProbabilityTheory Set

-- A constant hazard rate `2` from time `1` on `[1, 3]`: the lifetime built from an exponential
-- variable survives to `t ∈ [1, 3]` with probability `exp (-2 (t - 1))`.
example : ∃ τ : ℝ → ℝ, Measurable τ ∧
    ∀ t ∈ Icc (1 : ℝ) 3, (expMeasure 1).real {E | t < τ E} = Real.exp (-(2 * (t - 1))) := by
  have := isProbabilityMeasure_expMeasure (r := 1) one_pos
  obtain ⟨τ, hτ, hhaz⟩ := exists_measurable_hazard (hazard := fun _ => 2) (b := 1) (T := 3)
    (by norm_num) (fun _ _ => zero_le_two) intervalIntegrable_const
  refine ⟨τ, hτ, fun t ht => ?_⟩
  rw [measureReal_lt_eq_exp_of_hazard hτ (by norm_num) intervalIntegrable_const hhaz t ht,
    intervalIntegral.integral_const, smul_eq_mul, mul_comm]

-- On the degenerate interval `b = T` the hypothesis only says that there is no mass at or
-- before `b`, and the conclusion that the lifetime survives `b` almost surely.
example {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ] {τ : Ω → ℝ}
    (hτ : Measurable τ) (h0 : μ.real {ω | τ ω ≤ 0} = 0) : μ.real {ω | 0 < τ ω} = 1 := by
  have h := measureReal_lt_eq_exp_of_hazard (hazard := fun _ => (5 : ℝ)) hτ le_rfl
    intervalIntegrable_const (fun t ht => by
      rw [show t = 0 from le_antisymm ht.2 ht.1, h0, intervalIntegral.integral_same]) 0
    ⟨le_rfl, le_rfl⟩
  simpa using h

-- No random variable has the negative hazard rate `-1` on `[0, 1]`: it would survive to time `1`
-- with probability `e > 1`.
example {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ] {τ : Ω → ℝ}
    (hτ : Measurable τ) :
    ¬ ∀ t ∈ Icc (0 : ℝ) 1,
      μ.real {ω | τ ω ≤ t} = ∫ u in (0 : ℝ)..t, (-1 : ℝ) * μ.real {ω | u < τ ω} := by
  intro hhaz
  have h := measureReal_lt_eq_exp_of_hazard (hazard := fun _ => (-1 : ℝ)) hτ zero_le_one
    intervalIntegrable_const hhaz 1 ⟨zero_le_one, le_rfl⟩
  rw [intervalIntegral.integral_const] at h
  norm_num at h
  have h1 : μ.real {ω | 1 < τ ω} ≤ 1 := measureReal_le_one
  linarith [Real.add_one_lt_exp (show (1 : ℝ) ≠ 0 by norm_num)]
