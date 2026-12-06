/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.NumberTheory.OeisA114831
import Mathlib.Tactic.NormNum

/-!
# Tests for OEIS A114831

These tests check recursive terms with nonintegral harmonic means and derive convergence
of a positive shift and an eventual quantitative bound from `conjecture3_holds`.
-/

namespace MathlibExtTest.NumberTheory.OeisA114831

open Filter Topology MathlibExt.NumberTheory.OeisA114831Wanted

example : a 3 = 3 ∧ a 4 = 5 ∧ a 6 = 14 := by
  decide +kernel

example : Tendsto (fun n : ℕ => (a (n + 6) : ℝ) / (a (n + 5) : ℝ))
    atTop (nhds (Real.sqrt 3)) := by
  have h : Tendsto (fun n : ℕ => (a (n + 1) : ℝ) / (a n : ℝ))
      atTop (nhds (Real.sqrt 3)) := conjecture3_holds
  simpa only [Nat.add_assoc] using (tendsto_add_atTop_iff_nat 5).mpr h

example : ∃ N : ℕ, ∀ n ≥ N,
    |(a (n + 1) : ℝ) / (a n : ℝ) - Real.sqrt 3| < (1 / 100 : ℝ) := by
  have h : Tendsto (fun n : ℕ => (a (n + 1) : ℝ) / (a n : ℝ))
      atTop (nhds (Real.sqrt 3)) := conjecture3_holds
  simpa only [Real.dist_eq] using (Metric.tendsto_atTop.mp h) (1 / 100) (by norm_num)

end MathlibExtTest.NumberTheory.OeisA114831
