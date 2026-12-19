/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Analysis.Numerical.VanishingErrorRecurrence
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

open Filter Topology

-- A nonzero uniform error gives an invariant ceiling instead of convergence to zero.
example (a : ℕ → ℝ) (initial : a 0 ≤ 2)
    (step : ∀ n, a (n + 1) ≤ (1 / 2 : ℝ) * a n + 1) (n : ℕ) : a n ≤ 2 := by
  have bound := geometric_recurrence_le_of_tail_bound a (fun _ ↦ 1)
    (q := 1 / 2) (b := 2) (by norm_num) step 0 (by intros; norm_num) n
  rw [Nat.zero_add] at bound
  have h := mul_nonpos_of_nonneg_of_nonpos (pow_nonneg (by norm_num : 0 ≤ (1 / 2 : ℝ)) n)
    (sub_nonpos.mpr initial)
  linarith

-- The zero-gain case imposes no condition on the initial state.
example (u : ℕ → ℝ) (err : Tendsto (fun n ↦ dist (u (n + 1)) 3) atTop (𝓝 0)) :
    Tendsto u atTop (𝓝 3) := by
  exact tendsto_fixedPoint_of_vanishing_contraction_error (fun _ ↦ 3) u 3
    (q := 0) le_rfl zero_lt_one (by intros; simp) rfl err
