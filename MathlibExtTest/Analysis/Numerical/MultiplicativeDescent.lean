/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Analysis.Numerical.MultiplicativeDescent
import Mathlib.Tactic.NormNum

open Filter Topology BigOperators

private def kick (n : ℕ) : ℝ := if n = 0 then 1 else 0
private def energy (n : ℕ) : ℝ := if n = 1 then 2 else 1
private def spend (n : ℕ) : ℝ := if n = 1 then 1 else 0

private theorem kick_nonneg (n : ℕ) : 0 ≤ kick n := by
  by_cases h : n = 0 <;> simp [kick, h]

private theorem energy_nonneg (n : ℕ) : 0 ≤ energy n := by
  by_cases h : n = 1 <;> simp [energy, h]

private theorem spend_nonneg (n : ℕ) : 0 ≤ spend n := by
  by_cases h : n = 1 <;> simp [spend, h]

private theorem kick_summable : Summable kick := by
  apply summable_of_ne_finset_zero (s := ({0} : Finset ℕ))
  intro n hn
  simpa [kick] using hn

private theorem step_kick (n : ℕ) : energy (n + 1) + spend n ≤ (1 + kick n) * energy n := by
  cases n with
  | zero => norm_num [energy, spend, kick]
  | succ n => cases n <;> norm_num [energy, spend, kick]

-- The first multiplicative kick breaks the gain-one hypothesis, with no additive error.
example : ¬ energy 1 + spend 0 ≤ energy 0 := by norm_num [energy, spend]

example : descentGainProduct kick 1 = 2 := by
  norm_num [descentGainProduct, kick]

example : Summable spend ∧ ∃ l : ℝ, 0 ≤ l ∧ Tendsto energy atTop (𝓝 l) ∧
    l + (∑' k, spend k) ≤ Real.exp (∑' k, kick k) * energy 0 := by
  simpa using exists_limit_and_summable_of_multiplicative_descent energy spend kick (fun _ ↦ 0)
    energy_nonneg spend_nonneg kick_nonneg (fun _ ↦ le_rfl) kick_summable summable_zero
    (fun n ↦ by simpa using step_kick n)
