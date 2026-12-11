/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.InformationTheory.ExponentialTailTestingEnvelope
import Mathlib.LinearAlgebra.Matrix.Notation
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

open MeasureTheory ProbabilityTheory Real Set InformationTheory

-- A test accepting at least half the unit-rate observations must accept at least
-- a quarter of the rate-two observations. A single measurable tail achieves both.
example : ∃ g : ℝ → ℝ, Measurable g ∧ (∫ x, g x ∂expMeasure 1) = 1/2 ∧
    (∫ x, g x ∂expMeasure 2) = 1/4 ∧
    ∀ f : ℝ → ℝ, Measurable f → (∀ x, f x ∈ Icc (0:ℝ) 1) →
      1/2 ≤ (∫ x, f x ∂expMeasure 1) → 1/4 ≤ ∫ x, f x ∂expMeasure 2 := by
  have h := exponential_tail_testing_envelope (r := 2) (t := log 2)
    (by norm_num) (log_pos one_lt_two).le
  have e : exp (-(log 2)) = 1/2 := by rw [exp_neg,exp_log (by norm_num)]; norm_num
  have q : exp (-(2*log 2)) = 1/4 := by
    rw [show -(2*log 2) = -log 2 + -log 2 by ring,exp_add,e]; norm_num
  rw [e,q] at h
  exact ⟨_, measurable_const.indicator measurableSet_Ioi,h⟩
