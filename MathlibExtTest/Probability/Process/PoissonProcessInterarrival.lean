/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Probability.Process.PoissonProcessInterarrival
import Mathlib.Probability.Independence.InfinitePi

/-! Tests for the interarrival times of a Poisson process: hitting times on a path with constant
interarrival times, hitting times as sums of interarrival times, and the theorem applied to the
counting process of i.i.d. exponential interarrival times (non-vacuity). -/

namespace MathlibExtTest.Probability.Process.PoissonProcessInterarrival

open MeasureTheory ProbabilityTheory ProbabilityTheory.PoissonProcess
open scoped NNReal

/-- With every interarrival time equal to `1 / 2`, the counting process first reaches `k` at
`k / 2`. -/
example (k : ℕ) : (hittingTime (count fun _ (_ : Unit) ↦ (1 / 2 : ℝ)) k () : ℝ) = k / 2 := by
  rw [hittingTime_count (fun _ ↦ by norm_num) k]
  simp [arrivalTime, div_eq_mul_inv]

/-- No time is needed to reach `0`. -/
example (N : ℝ≥0 → Unit → ℕ) : hittingTime N 0 () = 0 :=
  hittingTime_zero N ()

/-- The hitting times are the partial sums of the interarrival times. -/
example (N : ℝ≥0 → Unit → ℕ) :
    (hittingTime N 2 () : ℝ) = interarrival N 0 () + interarrival N 1 () := by
  rw [← arrivalTime_interarrival]
  simp [arrivalTime, Finset.sum_range_succ]

/-- For the counting process of i.i.d. exponential interarrival times of rate `r > 0`, the
interarrival times of the counting process are again independent and exponential of rate `r`. -/
example {r : ℝ≥0} (hr : 0 < r) :
    iIndepFun (interarrival (count fun i (ω : ℕ → ℝ) ↦ ω i))
        (Measure.infinitePi fun _ : ℕ ↦ expMeasure r) ∧
      HasLaw (interarrival (count fun i (ω : ℕ → ℝ) ↦ ω i) 0) (expMeasure r)
        (Measure.infinitePi fun _ : ℕ ↦ expMeasure r) := by
  have := isProbabilityMeasure_expMeasure (NNReal.coe_pos.mpr hr)
  have hN := isPoissonProcess_count hr
    (fun i ↦ ⟨(measurable_pi_apply i).aemeasurable,
      Measure.infinitePi_map_eval (fun _ : ℕ ↦ expMeasure (r : ℝ)) i⟩)
    (iIndepFun_infinitePi (X := fun _ x ↦ x) fun _ ↦ measurable_id)
  exact ⟨hN.iIndepFun_interarrival hr, hN.hasLaw_interarrival hr 0⟩

end MathlibExtTest.Probability.Process.PoissonProcessInterarrival
