/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
import Mathlib.Analysis.Normed.Order.Lattice
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-!
# Integrals over unit intervals of a convergent function

For a continuous function `f : ℝ → ℝ` with `f(t) → L` as `t → ∞`, the integrals of `f` over the
unit intervals `[n, n + 1]` tend to `L` as the natural number `n` tends to infinity.

## Main results

* `tendsto_intervalIntegral_nat_add_one_of_tendsto`: `∫_n^{n+1} f → L`.
-/

@[expose] public section

open Filter Topology

namespace MathlibExt

/-- **Integrals over unit intervals follow the limit.** For a continuous function `f : ℝ → ℝ`
with `f(t) → L` as `t → ∞`, the integrals `∫_n^{n+1} f(s) ds` tend to `L` as the natural number
`n` tends to infinity.

Source: derived here. -/
theorem tendsto_intervalIntegral_nat_add_one_of_tendsto {f : ℝ → ℝ} (hf : Continuous f) {L : ℝ}
    (h : Tendsto f atTop (𝓝 L)) :
    Tendsto (fun n : ℕ => ∫ s in (n : ℝ)..(n + 1), f s) atTop (𝓝 L) := by
  rw [Metric.tendsto_atTop]
  intro ε hε
  obtain ⟨T, hT⟩ := Metric.tendsto_atTop.1 h (ε / 2) (by positivity)
  refine ⟨⌈T⌉₊, fun n hn => ?_⟩
  have hnT : T ≤ n := le_trans (Nat.le_ceil T) (by exact_mod_cast hn)
  have hsub : (∫ s in (n : ℝ)..(n + 1), f s) - L = ∫ s in (n : ℝ)..(n + 1), (f s - L) := by
    rw [intervalIntegral.integral_sub (hf.intervalIntegrable _ _) intervalIntegrable_const,
      intervalIntegral.integral_const]
    simp
  rw [Real.dist_eq, hsub]
  have hb := intervalIntegral.norm_integral_le_of_norm_le_const (a := (n : ℝ)) (b := n + 1)
    (C := ε / 2) (f := fun s => f s - L) fun s hs => by
      have hs' : (n : ℝ) < s := by
        rw [Set.uIoc_of_le (by linarith)] at hs
        exact hs.1
      exact (hT s (by linarith)).le
  rw [Real.norm_eq_abs] at hb
  have : |(n : ℝ) + 1 - n| = 1 := by norm_num
  rw [this, mul_one] at hb
  linarith

end MathlibExt
