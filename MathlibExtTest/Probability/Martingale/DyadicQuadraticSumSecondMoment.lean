/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Probability.Martingale.DyadicQuadraticSumSecondMoment
import Mathlib.Tactic.NormNum

/-! # Terminal intervals in dyadic quadratic sums -/

namespace MathlibExtTest.Probability.Martingale.DyadicQuadraticSumSecondMoment

open MeasureTheory
open scoped NNReal
open MathlibExt.Probability.Martingale (dyadicQuadVar)
open WantedExt.Probability.DyadicSquaredIncrementsSecondMoment

-- At zero there are no increments, irrespective of the initial value.
example {Ω : Type*} (M : ℝ≥0 → Ω → ℝ) (n : ℕ) (ω : Ω) : dyadicQuadVar M 0 n ω = 0 := by
  simp [dyadicQuadVar]

-- One complete half-interval and one truncated half-interval, for any process.
private lemma off_grid {Ω : Type*} (M : ℝ≥0 → Ω → ℝ) (ω : Ω) :
    dyadicQuadVar M (3 / 4) 1 ω =
      (M (1 / 2) ω - M 0 ω) ^ 2 + (M (3 / 4) ω - M (1 / 2) ω) ^ 2 := by
  have ceiling : ⌈(3 / 2 : ℝ)⌉₊ = 2 := (Nat.ceil_eq_iff (by decide)).mpr (by norm_num)
  have short : ¬(3 / 4 : ℝ≥0) ≤ 1 / 2 := by change ¬(3 / 4 : ℝ) ≤ 1 / 2; norm_num
  have last : (3 / 4 : ℝ≥0) ≤ 1 := by change (3 / 4 : ℝ) ≤ 1; norm_num
  norm_num [dyadicQuadVar, Finset.sum_range_succ, min_def, ceiling, short, last]

-- For the identity path this is 5/16, not the 1/2 from rounding T up to one.
example : dyadicQuadVar (fun t (_ : Unit) => (t : ℝ)) (3 / 4) 1 () = 5 / 16 := by
  rw [off_grid]; norm_num

-- Exercise the theorem itself at this same non-grid endpoint.
example {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
    {ℱ : Filtration ℝ≥0 ‹MeasurableSpace Ω›} {M : ℝ≥0 → Ω → ℝ} (hM : Martingale M ℱ μ)
    (hc : ℱ.IsComplete μ) (hr : ℱ.IsRightContinuous) (hcont : ∀ ω, Continuous fun t => M t ω)
    (h0 : ∀ᵐ ω ∂μ, M 0 ω = 0) (hb : ∀ᵐ ω ∂μ, ∀ t, |M t ω| ≤ 1) :
    (∫ ω, (M (1 / 2) ω ^ 2 + (M (3 / 4) ω - M (1 / 2) ω) ^ 2) ^ 2 ∂μ) ≤ 48 := by
  have h := Martingale.dyadic_squared_increments_second_moment_le 1 (3 / 4) 1 hM hc hr hcont h0
    zero_lt_one hb
  calc
    _ = ∫ ω, dyadicQuadVar M (3 / 4) 1 ω ^ 2 ∂μ := integral_congr_ae (h0.mono fun ω e => by
      simp only [off_grid, e, sub_zero])
    _ ≤ 48 := by simpa only [one_pow, mul_one] using h

end MathlibExtTest.Probability.Martingale.DyadicQuadraticSumSecondMoment
