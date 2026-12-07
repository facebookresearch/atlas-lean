/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.NumberTheory.ModularForms.RankinStripIntegral

open MetaMathlibExt Complex
open scoped Real

#check @rankin_integral_strip

-- The orthogonality behind Parseval's identity.
example : ∫ x in (0 : ℝ)..1, cexp (2 * π * I * ((3 : ℤ) : ℂ) * x) = 0 := by
  rw [integral_exp_two_pi_I_int]
  norm_num

example : ∫ x in (0 : ℝ)..1, cexp (2 * π * I * ((0 : ℤ) : ℂ) * x) = 1 := by
  rw [integral_exp_two_pi_I_int]
  simp

-- The zero series vanishes.
example (z : ℂ) : qSeries (fun _ => 0) z = 0 := by
  simp [qSeries]

-- Parseval's identity for `f = g = q`, the series with `a₁ = 1` and all other coefficients `0`:
-- `∫₀¹ |e^{2πi(x + iy)}|² dx = e^{-4πy}`.
example (y : ℝ) :
    ∫ x in (0 : ℝ)..1, qSeries (Pi.single 1 1) (x + y * I) *
        (starRingEnd ℂ) (qSeries (Pi.single 1 1) (x + y * I)) =
      Real.exp (-(4 * π * y)) := by
  have hs : Summable fun n : ℕ => ‖(Pi.single 1 1 : ℕ → ℂ) n‖ * Real.exp (-(2 * π * n * y)) :=
    summable_of_ne_finset_zero (s := {1}) fun n hn => by
      simp only [Finset.mem_singleton] at hn
      simp [hn]
  rw [integral_qSeries_mul_conj _ _ hs hs, tsum_eq_single 1]
  · simp
  · intro n hn
    simp [hn]
