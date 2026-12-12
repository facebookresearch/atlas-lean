/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Probability.DiscreteWeightedMoments
import Mathlib.Tactic.NormNum

/-! # Tests for translations of weighted moments -/

open ProbabilityTheory

-- The atom at zero contributes to the zeroth moment even for a shift by minus one.
example : HasSum (fun n : ℕ => ((n : ℝ) + (-1)) ^ 2 * (n : ℝ) ^ 0 *
    (if n = 0 then (-3 : ℝ) else 0)) (-3) := by
  let M : ℕ → ℝ := fun k => (0 : ℝ) ^ k * (-3)
  have h (i : ℕ) (_hi : i ≤ 2) : HasSum (fun n : ℕ => (n : ℝ) ^ (i + 0) *
      (if n = 0 then (-3 : ℝ) else 0)) (M (i + 0)) := by
    let f := fun n : ℕ => (n : ℝ) ^ (i + 0) * (if n = 0 then (-3 : ℝ) else 0)
    have hf : HasSum f (f 0) := hasSum_single 0 (fun n hn => by simp [f, hn])
    simpa [f, M] using hf
  simpa [M, Finset.sum_range_succ] using
    hasSum_shifted_discrete_moment (fun n => if n = 0 then (-3 : ℝ) else 0) M (-1) 2 0 h
