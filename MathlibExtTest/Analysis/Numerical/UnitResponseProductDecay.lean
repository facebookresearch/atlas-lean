/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Analysis.Numerical.UnitResponseProductDecay
import Mathlib.Tactic.NormNum

open Filter Topology BigOperators

private def gainFixture (b : ℝ) : ℕ → ℝ
  | 0 => b
  | n + 1 => if n % 2 = 0 then 2 else 0

private def unitFixture : ℕ → ℝ
  | 0 => 0
  | n + 1 => if n % 2 = 0 then 1 else 3

private theorem gainFixture_nonneg {b : ℝ} (hb : 0 ≤ b) (n : ℕ) : 0 ≤ gainFixture b n := by
  cases n with
  | zero => exact hb
  | succ n => by_cases h : n % 2 = 0 <;> simp [gainFixture, h]

private theorem unitFixture_bounded (n : ℕ) : unitFixture n ≤ 3 := by
  cases n with
  | zero => norm_num [unitFixture]
  | succ n => by_cases h : n % 2 = 0 <;> norm_num [unitFixture, h]

private theorem unitFixture_step (b : ℝ) (n : ℕ) :
    unitFixture (n + 1) = gainFixture b n * unitFixture n + 1 := by
  cases n with
  | zero => norm_num [gainFixture, unitFixture]
  | succ n =>
    change (if (n + 1) % 2 = 0 then (1 : ℝ) else 3) =
      (if n % 2 = 0 then 2 else 0) * (if n % 2 = 0 then 1 else 3) + 1
    by_cases h : n % 2 = 0
    · have hnext : (n + 1) % 2 ≠ 0 := by omega
      norm_num [h, hnext]
    · have hnext : (n + 1) % 2 = 0 := by omega
      norm_num [h, hnext]

-- The response is bounded by three even though a positive-index gain is two.
example (n : ℕ) : (∏ k ∈ Finset.range n, gainFixture 100 (1 + k)) ≤
    3 * (1 - 1 / 3) ^ n :=
  gain_product_le_geometric_of_bounded_unit_response (gainFixture 100) unitFixture
    (gainFixture_nonneg (by norm_num)) rfl (unitFixture_step 100) unitFixture_bounded 1 n
    (Nat.succ_pos 0)

-- The same finite bound need not hold from zero, but decay still does.
example : (3 : ℝ) * (1 - 1 / 3) < ∏ k ∈ Finset.range 1, gainFixture 100 k := by
  norm_num [Finset.prod_range_succ, gainFixture]

example : Tendsto (fun n ↦ ∏ k ∈ Finset.range n, gainFixture 100 (0 + k)) atTop (𝓝 0) :=
  tendsto_gain_product_zero_of_bounded_unit_response (gainFixture 100) unitFixture
    (gainFixture_nonneg (by norm_num)) rfl (unitFixture_step 100) unitFixture_bounded 0
