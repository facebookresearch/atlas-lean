/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import Domains.Economics.MechanismDesign.TwoValueBuyerPrior
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

/-!
# Tests for the buyer with value 1 or 3 under every prior

At `p = 1 / 2` the bound is `3 / 2`, at `p = 1 / 4` it is `1`, and at the threshold `p = 1 / 3`
both posted prices earn `1`.
-/

namespace DomainsTest.Economics.MechanismDesign.TwoValueBuyerPrior

open MathlibExt.Economics.Screening MathlibExt.Economics.TwoValueBuyer

example (m : Menu) (hm : ProbabilityMenu m) (hir : IndividuallyRational 1 3 m)
    (hic : IncentiveCompatible 1 3 m) : revenueAt (1 - 1 / 2) (1 / 2) m ≤ 3 / 2 := by
  have := revenueAt_le_max (1 / 2) (by norm_num) m hm hir hic
  rw [max_eq_right (by norm_num)] at this
  linarith

example (m : Menu) (hm : ProbabilityMenu m) (hir : IndividuallyRational 1 3 m)
    (hic : IncentiveCompatible 1 3 m) : revenueAt (1 - 1 / 4) (1 / 4) m ≤ 1 := by
  have := revenueAt_le_max (1 / 4) (by norm_num) m hm hir hic
  rwa [max_eq_left (by norm_num)] at this

example : thresholdMenu (1 / 4) = postedOne := by
  simp only [thresholdMenu]
  norm_num

example : thresholdMenu (1 / 2) = postedThree := by
  simp only [thresholdMenu]
  norm_num

/-- At the threshold both posted prices earn `1`. -/
example : revenueAt (1 - 1 / 3) (1 / 3) postedOne = 1 ∧
    revenueAt (1 - 1 / 3) (1 / 3) postedThree = 1 := by
  simp only [revenueAt, postedOne, postedThree]
  norm_num

/-- Full extraction is excluded: it is not incentive compatible, and at `p = 1 / 2` it would earn
more than the bound. -/
example : max (1 : ℝ) (3 * (1 / 2)) < revenueAt (1 - 1 / 2) (1 / 2) fullExtraction := by
  simp only [revenueAt, fullExtraction]
  norm_num

end DomainsTest.Economics.MechanismDesign.TwoValueBuyerPrior
