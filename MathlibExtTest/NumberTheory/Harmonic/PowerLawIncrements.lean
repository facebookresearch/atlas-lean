/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.NumberTheory.Harmonic.PowerLawIncrements
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # Boundary cases for sequences with power-law increments -/

open Asymptotics Filter MetaMathlibExt
open scoped Topology

private theorem shifted_steps (c κ α : ℝ) :
    HasPowerLawIncrements (fun n => c + κ * generalizedHarmonic α n) κ α := by
  intro n
  change (c + κ * generalizedHarmonic α (n + 1)) - (c + κ * generalizedHarmonic α n) = _
  rw [generalizedHarmonic_succ, div_eq_mul_inv]
  ring

-- In the exact formula the shift survives unchanged, including the empty sum at n = 0.
example {P : ℕ → ℝ} {c κ α : ℝ} (h : HasPowerLawIncrements P κ α) (h₀ : P 0 = c) (n : ℕ) :
    P n = c + κ * ∑ k ∈ Finset.range n, ((((k + 1 : ℕ) : ℝ) ^ α)⁻¹) := by
  rw [h.eq_generalizedHarmonic n, h₀, generalizedHarmonic_eq_sum_range]

-- Exponent zero gives an affine function, with an arbitrary (possibly negative) intercept.
example (c κ : ℝ) (hκ : 0 < κ) :
    (fun n : ℕ => c + κ * (n : ℝ)) ~[atTop] fun n : ℕ => κ * n := by
  have h : HasPowerLawIncrements (fun n : ℕ => c + κ * n) κ 0 := by
    intro n
    simp only [Nat.cast_succ, Nat.cast_add, Nat.cast_one, Real.rpow_zero, div_one]
    ring
  simpa only [sub_zero, div_one, Real.rpow_one] using h.isEquivalent_rpow hκ zero_lt_one

-- At exponent -1 the increments are 1,2,3,...; the quadratic coefficient must be 1/2.
example (c : ℝ) : (fun n : ℕ => c + (n : ℝ) * (n + 1) / 2) ~[atTop]
    fun n : ℕ => (1 / 2 : ℝ) * (n : ℝ) ^ 2 := by
  have h : HasPowerLawIncrements (fun n : ℕ => c + (n : ℝ) * (n + 1) / 2) 1 (-1) := by
    intro n
    simp only [Nat.cast_succ, Nat.cast_add, Nat.cast_one,
      Real.rpow_neg (by positivity : 0 ≤ (n : ℝ) + 1), Real.rpow_one, div_inv_eq_mul, one_mul]
    ring
  simpa only [show (1 : ℝ) - -1 = 2 by norm_num, Real.rpow_two] using
    h.isEquivalent_rpow zero_lt_one (by norm_num)

-- Critical growth ignores the arbitrary shift and the zeros of log at indices zero and one.
example (c κ : ℝ) (hκ : 0 < κ) :
    (fun n => c + κ * generalizedHarmonic 1 n) ~[atTop] fun n : ℕ => κ * Real.log n :=
  (shifted_steps c κ 1).isEquivalent_log hκ

example (c : ℝ) : ¬ BddAbove (Set.range fun n => c + 2 * generalizedHarmonic 1 n) := by
  rw [(shifted_steps c 2 1).bddAbove_range_iff (by norm_num)]
  exact lt_irrefl _

-- The same construction with exponent two converges, without fixing a special starting value.
example (c : ℝ) : ∃ L : ℝ, Tendsto (fun n => c + 2 * generalizedHarmonic 2 n) atTop (𝓝 L) :=
  ((shifted_steps c 2 2).exists_tendsto_iff (by norm_num)).2 (by norm_num)

-- At a negative start the uniform lower bound is P 0, not zero.
example (α : ℝ) (n : ℕ) : -5 ≤ -5 + 3 * generalizedHarmonic α n := by
  simpa only [generalizedHarmonic_zero, mul_zero, add_zero] using
    (shifted_steps (-5) 3 α).monotone (by norm_num) (Nat.zero_le n)
