/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.GameTheory.MechanismDesign.ThreeTypeRevenue
import Mathlib.Algebra.Order.Archimedean.Real.Basic
import Mathlib.Tactic.NormNum

namespace MathlibExtTest.GameTheory.MechanismDesign.ThreeTypeRevenue

open MathlibExt.GameTheory.MechanismDesign.ThreeTypeRevenue

example : ∑ t : BuyerType, mass t = 1 := mass_sum

-- The lottery menu's entries: the left singleton is the half-item lottery `(1/2, 0; 1/2)`,
-- the right singleton is delivered for certain at `2`, and the bundle costs `5`.
example : ((menuOutcome .lottery .left).alloc .first, (menuOutcome .lottery .left).alloc .second,
    (menuOutcome .lottery .left).payment) = (1 / 2, 0, 1 / 2) := by
  norm_num [menuOutcome, gets, charge, coinMean, indicator]

example : ((menuOutcome .lottery .right).alloc .first, (menuOutcome .lottery .right).alloc .second,
    (menuOutcome .lottery .right).payment) = (0, 1, 2) := by
  norm_num [menuOutcome, gets, charge, coinMean, indicator]

example : ((menuOutcome .lottery .bundle).alloc .first,
    (menuOutcome .lottery .bundle).alloc .second, (menuOutcome .lottery .bundle).payment) =
      (1, 1, 5) := by
  norm_num [menuOutcome, gets, charge, coinMean, indicator]

-- The lottery's coin: the first item and the charge `1` on success, nothing on failure.
example : (gets .lottery .left true .first, gets .lottery .left true .second,
    gets .lottery .left false .first, gets .lottery .left false .second) =
      (true, false, false, false) := by decide

example : (charge .lottery .left true, charge .lottery .left false) = (1, 0) := by
  norm_num [charge]

-- The right singleton is not randomized: the second item and the charge `2` on both coins.
example (coin : Bool) : gets .lottery .right coin .second = true ∧
    gets .lottery .right coin .first = false ∧ charge .lottery .right coin = 2 := by
  cases coin <;> norm_num [gets, charge]

-- The bundle delivers both items at `5`, and the outside option nothing at `0`, on both coins.
example (coin : Bool) : gets .lottery .bundle coin .first = true ∧
    gets .lottery .bundle coin .second = true ∧ charge .lottery .bundle coin = 5 := by
  cases coin <;> norm_num [gets, charge]

example (coin : Bool) : gets .lottery .outside coin .first = false ∧
    gets .lottery .outside coin .second = false ∧ charge .lottery .outside coin = 0 := by
  cases coin <;> norm_num [gets, charge]

-- Utility rows in the order outside, left lottery, right singleton, bundle.
example : (utility .left (menuOutcome .lottery .outside),
    utility .left (menuOutcome .lottery .left), utility .left (menuOutcome .lottery .right),
    utility .left (menuOutcome .lottery .bundle)) = (0, 1 / 2, -2, -3) :=
  utility_table .lottery .left

example : (utility .right (menuOutcome .lottery .outside),
    utility .right (menuOutcome .lottery .left), utility .right (menuOutcome .lottery .right),
    utility .right (menuOutcome .lottery .bundle)) = (0, -1 / 2, 0, -3) :=
  utility_table .lottery .right

-- Both high-to-singleton deviations tie on utility. The bundle wins on its payment.
example : (utility .high (menuOutcome .lottery .outside),
    utility .high (menuOutcome .lottery .left), utility .high (menuOutcome .lottery .right),
    utility .high (menuOutcome .lottery .bundle)) = (0, 1, 1, 1) := utility_table .lottery .high

example : (menuOutcome .lottery .right).payment < (menuRule .lottery .high).payment := by
  norm_num [menuOutcome, menuRule, chosen, charge, coinMean]

-- The right type is indifferent to opting out; the tie goes to the paid entry.
example : chosen .right = .right ∧
    (menuOutcome .lottery .outside).payment < (menuRule .lottery .right).payment := by
  norm_num [menuOutcome, menuRule, chosen, charge, coinMean]

-- The truthful expected payments are `1/2`, `2`, `5`.
example : ((menuRule .lottery .left).payment, (menuRule .lottery .right).payment,
    (menuRule .lottery .high).payment) = (1 / 2, 2, 5) := by
  norm_num [menuRule, menuOutcome, chosen, charge, coinMean]

-- The left type's realized utility is `1` on success and `0` on failure, so IR holds per coin.
example : (realizedUtility .left .lottery .left true,
    realizedUtility .left .lottery .left false) = (1, 0) := by
  norm_num [realizedUtility, value, gets, charge, indicator]

example : separateRevenue 3 3 = 3 := separateRevenue_three

example : bundleRevenue 6 = 3 := bundleRevenue_six

example : sSup {r : ℝ | ∃ p q : ℝ, 0 ≤ p ∧ 0 ≤ q ∧ separateRevenue p q = r} = 3 :=
  separate_optimum.csSup_eq

example : sSup {r : ℝ | ∃ p : ℝ, 0 ≤ p ∧ bundleRevenue p = r} = 3 :=
  bundle_optimum.csSup_eq

example : revenue (menuRule .lottery) = 25 / 8 := lottery_revenue

example (rule : BuyerType → ExpectedOutcome) (hf : Feasible rule) (ht : Truthful rule)
    (hir : IndividuallyRational rule) : revenue rule ≤ 7 / 2 := revenue_le rule hf ht hir

example : sSup {r : ℝ | ∃ rule : BuyerType → ExpectedOutcome,
    Feasible rule ∧ Truthful rule ∧ IndividuallyRational rule ∧ revenue rule = r} = 7 / 2 :=
  optimal_revenue.csSup_eq

-- Breaking both simple benchmarks does not establish lottery optimality or superiority
-- to all deterministic menus.
example : ¬ (∀ rule : BuyerType → ExpectedOutcome,
    Feasible rule → Truthful rule → IndividuallyRational rule →
      revenue rule ≤ revenue (menuRule .lottery)) := by
  intro h
  have hd := h (menuRule .deterministic) (menu_feasible _) (menu_truthful _) (menu_ir _)
  rw [deterministic_revenue, lottery_revenue] at hd
  norm_num at hd

end MathlibExtTest.GameTheory.MechanismDesign.ThreeTypeRevenue
