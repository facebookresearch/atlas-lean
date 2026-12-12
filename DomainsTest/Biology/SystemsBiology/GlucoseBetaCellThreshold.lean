/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import Domains.Biology.SystemsBiology.GlucoseBetaCellThreshold
import Mathlib.Tactic.NormNum

/-!
# Tests for the glucose threshold and the domain of the storage rates

The parameter probes below use the explicit formula for `u₂` in the appendix “Transition
functions” of Gallenberger et al. (2012), doi:10.1186/1742-4682-9-46. They distinguish the sign
of a transition *coefficient* from positivity of all independent parameters.
-/

namespace GlucoseBetaCell

example : IsCycleEquilibrium 1 4 2 3 1 2 8 6 12 := by
  norm_num [IsCycleEquilibrium]

example (b s m : ℝ) (he : IsCycleEquilibrium 1 4 2 3 1 1 b s m) :
    b = 0 ∧ s = 0 ∧ m = 0 := by
  have h := (isCycleEquilibrium_iff (p₁ := 1) (p₂ := 4) (p₃ := 2) (p₅ := 1)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) 3 1 b s m).mp he
  norm_num [threshold] at h
  exact h

example : ((2 : ℝ) - (1 + 1 * 1) * 1 = 0 ∧ (1 / 4 : ℝ) / 1 * 4 - 1 * 1 = 0) := by
  apply (blood_balance_iff (g := 1) (p₈ := 1) (p₉ := 1 / 4) (bv := 1)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) 2 1 1 1 4).2
  norm_num

-- An actual positive solution to the three stationary storage equations: total provision
-- balances secretion, and the second balance determines the reserve pool from the first.
example : (-(1 + 3 : ℝ) * 2 + 2 * 3 + 1 * 2 * 1 = 0 ∧
    (1 : ℝ) * 2 - 2 * 3 + 2 * 2 * 1 = 0 ∧ (4 : ℝ) * (1 - 1) = 0) := by
  apply (storage_balance_iff (u₂ := 2) (p₁₁ := 4) (by norm_num) (by norm_num)
    1 1 2 3 2 2 3 1 1).2
  norm_num

-- An importing client can recover the strict outward sign from the exact boundary velocity.
example :
    let d := unitHillStorageRateDenominator (1 / 2) (1 / 4) 1 1
    let u₂ := -((1 / 4 : ℝ) * (1 / 2) * 1) / d
    let u₃ := (1 / 2 : ℝ) * 1 * 1 / (1 + 1)
    u₂ * (1 / 2) + u₃ * 1 * (1 / 8) < 0 := by
  exact lt_of_eq_of_lt outward_releasable_pool_velocity.2.2.2.2.2 (by norm_num)

-- The singular witness rules out a rate at any nonzero stationary cell population, without
-- using Lean's convention for division by zero.
example {g b s m u₂ : ℝ} (hb : b ≠ 0) (hc : IsCycleEquilibrium 1 1 1 2 1 g b s m) :
    unitHillStorageRateDenominator (1 / 2) (1 / 4) 3 g * u₂ ≠ -(1 / 4) * (1 / 2) * g := by
  intro hu
  exact singular_storage_rate_at_threshold.2.2 ⟨g, b, s, m, u₂, hb, hc, hu⟩

end GlucoseBetaCell
