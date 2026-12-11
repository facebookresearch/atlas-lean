/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import Domains.Biology.Phylogenetics.BranchingCoalescingOffspringLaw
import Mathlib.Tactic.NormNum

/-! # Checks for the branching–coalescing color law -/

@[expose] public section

open Phylogenetics.BranchingCoalescing

private def unitRates : Rates := ⟨1, 1, 1, by norm_num, by norm_num, by norm_num⟩

example : unitRates.convergent (0 : unitInterval) 1 0 = 1 / 3 := by
  norm_num [Rates.convergent, unitRates]

example : unitRates.convergent (1 : unitInterval) 2 0 = 8 / 9 := by
  norm_num [Rates.convergent, unitRates]

example : (∑' n, unitRates.offspring 0 n) = 1 := (unitRates.offspring 0).tsum_coe

private noncomputable def factorialRates : Rates :=
  ⟨1 / 2, 1, 1 / 2, by norm_num, by norm_num, by norm_num⟩

-- Here ρⱼ = j, so the founding color's mean reduces to (e - 1) / 2.
example : MathlibExt.Probability.GaltonWatson.mean (factorialRates.offspring 0).toMeasure =
    ENNReal.ofReal ((NormedSpace.exp (1 : ℝ) - 1) / 2) := by
  have hp (n : ℕ) : (∏ i ∈ Finset.range n, (1 + (i : ℝ))⁻¹) = (n.factorial : ℝ)⁻¹ := by
    induction n with
    | zero => simp
    | succ n ih =>
      rw [Finset.prod_range_succ, ih, Nat.factorial_succ, Nat.cast_mul, Nat.cast_add_one,
        mul_inv_rev, add_comm (n : ℝ) 1]
  have hs : HasSum (fun n : ℕ => (n.factorial : ℝ)⁻¹) (NormedSpace.exp (1 : ℝ)) := by
    simpa only [one_pow, one_div] using NormedSpace.expSeries_div_hasSum_exp (1 : ℝ)
  have he := hs.summable.tsum_eq_zero_add
  rw [hs.tsum_eq] at he
  simp only [Nat.factorial_zero, Nat.cast_one, inv_one] at he
  rw [factorialRates.mean_offspring.2]
  congr 1
  norm_num only [factorialRates, show 1 / 2 + 1 / 2 = (1 : ℝ) by norm_num, mul_one, hp]
  linarith
