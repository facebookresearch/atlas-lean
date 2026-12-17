/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Probability.Queueing.RealServerErlangC
import Mathlib.Tactic.NormNum

/-! # Bracketing the continued Erlang C value at noninteger staffing -/

open MeasureTheory ProbabilityTheory Real Set

-- At load 1/2 the exact one- and two-server delay probabilities are 1/2 and 1/10.
-- The real-server continuation at 3/2 is strictly between these two values.
example :
    let C := fun s : ℝ ↦ (∫ x in Ioi (0 : ℝ), 1 / 2 * x * (1 + x) ^ (s - 1) *
      exp (-(1 / 2 * x)))⁻¹
    C (3 / 2) ∈ Ioo (1 / 10) (1 / 2) := by
  intro C
  obtain ⟨hi, hanti, _⟩ := erlangC_real_server_formula
  have h1 : C 1 = 1 / 2 := by
    have h := hi (1 / 2) (by norm_num) 1 (by norm_num)
    change C (1 : ℕ) = _ at h
    norm_num [Finset.sum_range_succ, Nat.factorial] at h; exact h
  have h2 : C 2 = 1 / 10 := by
    have h := hi (1 / 2) (by norm_num) 2 (by norm_num)
    change C (2 : ℕ) = _ at h
    norm_num [Finset.sum_range_succ, Nat.factorial] at h; exact h
  have decreasing : StrictAntiOn C (Ioi (1 / 2 : ℝ)) := hanti _ (by norm_num)
  rw [← h2, ← h1]; constructor <;> apply decreasing <;> norm_num
