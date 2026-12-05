/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import Domains.Economics.Finance.FounderSuccession
import Mathlib.Tactic.NormNum

/-! # Regression tests for the founder succession model -/

open Set

namespace Domains.Economics.Finance

-- With vF = 6, B = 2 and half the shares retained, capped diversion pays 18/5 to the
-- founder at date 3; the stock sale adds 12/5 and the amenity adds 2.
example : FounderSuccessionOutcome 6 10 2 1 40 (1 / 5) none (1 / 2) (1 / 5) 0 8 := by
  rw [founderSuccessionOutcome_none_iff] <;> norm_num [mem_Icc]

-- For a dispersed stake, zero diversion is not a family best response to a positive cap.
example : ¬ FounderSuccessionOutcome 6 10 2 1 40 (1 / 5) none (1 / 2) 0 0 8 := by
  rw [founderSuccessionOutcome_none_iff] <;> norm_num [mem_Icc]

-- For negative family revenue, diversion to the cap would lower the date-3 payoff from
-- −1/2 to −3/4. The family branch with mandatory cap diversion excludes this revenue.
example :
    (1 / 2 : ℝ) * (1 - 1 / 2) * (-1) + (1 / 2) * (-1) < (1 / 2 : ℝ) * (-1) ∧
    ¬ FounderSuccessionOutcome (-1) 2 0 0 4 (1 / 2) none (1 / 2) (1 / 2) 0 (-1) := by
  constructor
  · norm_num
  · rw [founderSuccessionOutcome_none_iff] <;> norm_num [mem_Icc]

-- With the entire firm retained, a switch from zero diversion to the cap changes neither
-- the date-3 payoff nor total welfare; both choices are admitted by the public model.
example : FounderSuccessionOutcome 6 10 2 1 40 (1 / 5) none 1 0 0 8 ∧
    FounderSuccessionOutcome 6 10 2 1 40 (1 / 5) none 1 (1 / 5) 0 8 := by
  constructor <;> rw [founderSuccessionOutcome_none_iff] <;> norm_num [mem_Icc]

-- Interior optimum: m = 5/40. The manager gets 1/4 in wages and 3/4 in private benefits.
-- The founder receives 9 in dividends and fair proceeds together and pays 5/16 to monitor.
private theorem interiorOutcome :
    FounderSuccessionOutcome 6 10 2 1 40 (1 / 5) (some (1 / 40))
      (1 / 2) (1 / 5) (1 / 8) (139 / 16) := by
  rw [founderSuccessionOutcome_some_iff] <;> norm_num [mem_Icc, min_def]

-- Zero wages leave the manager with only 3/4, below the outside option 1. The otherwise
-- correct candidate welfare would be 143/16.
example : ¬ FounderSuccessionOutcome 6 10 2 1 40 (1 / 5) (some 0)
    (1 / 2) (1 / 5) (1 / 8) (143 / 16) := by
  rw [founderSuccessionOutcome_some_iff] <;> norm_num [mem_Icc, min_def]

-- The wage w = −1/20 would satisfy participation and the other professional constraints at
-- α = m = 0, but is inadmissible because the wage must be nonnegative.
example : ¬ FounderSuccessionOutcome 6 10 2 1 40 (1 / 5) (some (-(1 / 20)))
    0 (1 / 5) 0 (17 / 2) := by
  rw [founderSuccessionOutcome_some_iff] <;> norm_num [mem_Icc, min_def]

-- Wage zero is admissible when private benefits meet participation exactly. The founder receives
-- 9 before monitoring costs of 1/5. A zero family revenue does not restrict the professional offer.
example : FounderSuccessionOutcome 0 10 2 1 40 (1 / 5) (some 0)
    (2 / 5) (1 / 5) (1 / 10) (44 / 5) := by
  rw [founderSuccessionOutcome_some_iff] <;> norm_num [mem_Icc, min_def]

-- The 1/20 cap binds, the manager keeps no private benefits, and the founder's welfare is
-- 9 less the 1/20 monitoring cost. The family's amenity is not added.
example : FounderSuccessionOutcome 6 10 2 1 40 (1 / 20) (some (1 / 10))
    (1 / 2) (1 / 20) (1 / 20) (179 / 20) := by
  rw [founderSuccessionOutcome_some_iff] <;> norm_num [mem_Icc, min_def]

-- With a zero cap, there is no monitoring even at full ownership, so the manager needs
-- a wage of 1, and the founder receives the other 9 with no monitoring cost.
example : FounderSuccessionOutcome 6 10 2 1 40 0 (some (1 / 10)) 1 0 0 9 := by
  rw [founderSuccessionOutcome_some_iff] <;> norm_num [mem_Icc, min_def]

-- Independently check the date-2 payoff at the optimum and at a feasible monitoring level
-- above the cap: the latter recovers more dividends but costs more overall.
example : (1 / 2 : ℝ) * (1 - 1 / 40 - 1 / 5 + 1 / 8) * 10 - 40 * (1 / 8) ^ 2 / 2 =
    67 / 16 ∧
    (1 / 2 : ℝ) * (1 - 1 / 40 - 1 / 5 + 1 / 5) * 10 - 40 * (1 / 4) ^ 2 / 2 = 29 / 8 := by
  norm_num

-- A client can use the optimal-monitoring theorem without opening the model definition.
example : IsMaxOn (fun t : ℝ ↦ 1 / 2 * (1 - 1 / 40 - 1 / 5 + min t (1 / 5)) * 10 -
    40 * t ^ 2 / 2) (Icc 0 1) (1 / 8) :=
  interiorOutcome.isMaxOn_monitoring.1

end Domains.Economics.Finance
