/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import Domains.Biology.Ecology.BevertonHoltCushingHensonPeriodicAverage
import Mathlib.Tactic.NormNum

/-!
# Tests for `Domains.Biology.Ecology.BevertonHoltCushingHensonPeriodicAverage`

The hypotheses of `periodic_average_lt` hold together: for `ν = 2` and the `2`-periodic carrying
capacities `1, 2, 1, 2, …`, the first Cushing–Henson theorem gives an initial population whose
orbit is `2`-periodic, and the average of that orbit over a period is then strictly below the
average carrying capacity `3/2`.
-/

namespace DomainsTest.Biology.Ecology.BevertonHoltCushingHensonPeriodicAverage

open Finset
open Domains.Biology.Ecology.BevertonHoltCushingHenson (orbit exists_unique_periodic_attractor)
open Domains.Biology.Ecology.BevertonHoltCushingHensonPeriodicAverage (periodic_average_lt)

-- The carrying capacities `1, 2, 1, 2, …`.
private def alternatingCapacity (t : ℕ) : ℝ := if t % 2 = 0 then 1 else 2

private theorem alternatingCapacity_pos (t : ℕ) : 0 < alternatingCapacity t := by
  unfold alternatingCapacity
  split_ifs <;> norm_num

private theorem alternatingCapacity_periodic : Function.Periodic alternatingCapacity 2 :=
  fun t => by simp [alternatingCapacity, Nat.add_mod_right]

-- The average carrying capacity over a period is `3/2`.
private theorem average_alternatingCapacity :
    (∑ t ∈ range 2, alternatingCapacity t) / ((2 : ℕ) : ℝ) = 3 / 2 := by
  simp [Finset.sum_range_succ, alternatingCapacity]
  norm_num

-- A positive initial population with a `2`-periodic orbit exists, and the average of its orbit
-- over a period is strictly below `3/2`.
example : ∃ x₀ : ℝ, 0 < x₀ ∧ Function.Periodic (orbit 2 alternatingCapacity x₀) 2 ∧
    (∑ t ∈ range 2, orbit 2 alternatingCapacity x₀ t) / ((2 : ℕ) : ℝ) < 3 / 2 := by
  obtain ⟨x₀, hx₀, hper, -, -⟩ := exists_unique_periodic_attractor (ν := 2) (by norm_num)
    (p := 2) (by norm_num) alternatingCapacity_pos alternatingCapacity_periodic
  refine ⟨x₀, hx₀, hper, ?_⟩
  have h := (periodic_average_lt (ν := 2) (by norm_num) (p := 2) (by norm_num)
    alternatingCapacity_pos alternatingCapacity_periodic hx₀ hper).2
    ⟨0, 1, by norm_num [alternatingCapacity]⟩
  rwa [average_alternatingCapacity] at h

end DomainsTest.Biology.Ecology.BevertonHoltCushingHensonPeriodicAverage
