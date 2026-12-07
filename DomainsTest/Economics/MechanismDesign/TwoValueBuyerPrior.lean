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

At high-type priors `1 / 2` and `1 / 4`, the bounds are `3 / 2` and `1`. Both prices earn `1`
at `p = 1 / 3`, where the rule chooses price `1`. Three controls isolate failed hypotheses.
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
example : ProbabilityMenu fullExtraction ∧ IndividuallyRational 1 3 fullExtraction ∧
    ¬ IncentiveCompatible 1 3 fullExtraction ∧
    max (1 : ℝ) (3 * (1 / 2)) < revenueAt (1 - 1 / 2) (1 / 2) fullExtraction := by
  refine ⟨fullExtraction_probabilityMenu, fullExtraction_individuallyRational,
    fullExtraction_not_incentiveCompatible, ?_⟩
  norm_num [revenueAt, fullExtraction]

/-- The rule selects price `1` at the tie, even though price `3` earns the same revenue. -/
example : thresholdMenu (1 / 3) = postedOne := by
  simp only [thresholdMenu, le_refl, ite_true]

/-- Negative `p` breaks the linear bound even for an IR, IC probability menu. -/
example : let m : Menu := ⟨0, 0, 1, 1⟩
    ProbabilityMenu m ∧ IndividuallyRational 1 3 m ∧ IncentiveCompatible 1 3 m ∧
      revenueAt (1 - (-1 : ℝ)) (-1) m = -1 ∧
      (1 - 3 * (-1 : ℝ)) * m.qL + 3 * (-1 : ℝ) * m.qH = -3 ∧
      ¬ (revenueAt (1 - (-1 : ℝ)) (-1) m ≤
        (1 - 3 * (-1 : ℝ)) * m.qL + 3 * (-1 : ℝ) * m.qH) := by
  norm_num [ProbabilityMenu, IndividuallyRational, IncentiveCompatible, utility, revenueAt]

/-- Quantities of `2` pass IR and IC but are not probabilities, and the capped bound fails. -/
example : let m : Menu := ⟨2, 2, 2, 2⟩
    IndividuallyRational 1 3 m ∧ IncentiveCompatible 1 3 m ∧ ¬ ProbabilityMenu m ∧
      revenueAt (1 - 1 / 2) (1 / 2) m = 2 ∧
      max (1 : ℝ) (3 * (1 / 2)) < revenueAt (1 - 1 / 2) (1 / 2) m := by
  norm_num [ProbabilityMenu, IndividuallyRational, IncentiveCompatible, utility, revenueAt,
    max_eq_right (by norm_num : (1 : ℝ) ≤ 3 * (1 / 2))]

end DomainsTest.Economics.MechanismDesign.TwoValueBuyerPrior
