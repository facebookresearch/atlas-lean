/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Analysis.Numerical.VariableGainSummableError
import Mathlib.Tactic.NormNum

open Filter Topology BigOperators

example (a q : ℕ → ℝ) (h0 : ∀ n, 0 ≤ q n) (h1 : ∀ n, q n ≤ 1)
    (step : ∀ n, a (n + 1) ≤ q n * a n) (N n : ℕ) :
    a (N + n) ≤ (∏ k ∈ Finset.range n, q (N + k)) * a N := by
  simpa using recurrence_le_restart_product_add_error a q (fun _ ↦ 0) h0 h1
    (fun _ ↦ le_rfl) (fun k ↦ by simpa using step k) N n

private def firstZero (n : ℕ) : ℝ := if n = 0 then 0 else 1
private def initialImpulse (n : ℕ) : ℝ := if n = 0 then 1 else 0

-- One zero could kill the initial product while a summable impulse survives forever.
example : (∀ n, 0 ≤ firstZero n ∧ firstZero n ≤ 1) ∧
    (∀ n, 0 ≤ initialImpulse n) ∧ Summable initialImpulse ∧
    (∀ n, firstZero (n + 1) ≤ firstZero n * firstZero n + initialImpulse n) ∧
    Tendsto (fun n ↦ ∏ k ∈ Finset.range n, firstZero k) atTop (𝓝 0) ∧
    ¬ Tendsto firstZero atTop (𝓝 0) := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro n
    by_cases h : n = 0 <;> simp [firstZero, h]
  · intro n
    by_cases h : n = 0 <;> simp [initialImpulse, h]
  · apply summable_of_ne_finset_zero (s := ({0} : Finset ℕ))
    intro n hn
    simpa [initialImpulse] using hn
  · intro n
    cases n <;> simp [firstZero, initialImpulse]
  · apply (tendsto_congr' (f₂ := fun _ ↦ (0 : ℝ)) ?_).mpr tendsto_const_nhds
    refine eventually_atTop.mpr ⟨1, fun n hn ↦ ?_⟩
    exact Finset.prod_eq_zero (Finset.mem_range.mpr (Nat.lt_of_succ_le hn)) rfl
  · intro h
    obtain ⟨N, hN⟩ := Metric.tendsto_atTop.mp h (1 / 2) (by norm_num)
    have contradiction := hN (N + 1) (Nat.le_succ N)
    norm_num [firstZero, Real.dist_eq] at contradiction
