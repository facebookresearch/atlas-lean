/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Domains.Economics.ScreeningOptimality
import Mathlib.Tactic.NormNum

/-!
# Solved exercises: two-type screening

The exercises progress from evaluating utilities to certifying menus and isolating the
hypotheses that prevent counterexamples. All calculations use the production menu model.
-/

public section

namespace MathlibExt.Economics.Screening.Exercises

/-- Exercise 9.1 (compute): at qualities 1 and 3 and prices 1 and 4, the gains from
trading up are −1 for type 1 and 1 for type 2. Each type prefers its assigned contract. -/
theorem exercise09_1_tradeUpGains :
    let m : Menu := ⟨1, 1, 3, 4⟩
    utility 1 m.qH m.tH - utility 1 m.qL m.tL = -1 ∧
      utility 2 m.qH m.tH - utility 2 m.qL m.tL = 1 ∧
      IncentiveCompatible 1 2 m := by
  dsimp only
  refine ⟨by norm_num [utility], by norm_num [utility], ?_⟩
  rw [incentiveCompatible_iff_paymentDifference]
  norm_num

/-- Exercise 9.2 (prove): for types 1 and 2, offering both buyers quality 1 at price 1 is
feasible. Pooling makes the reports equally attractive; participation also holds at this price. -/
theorem exercise09_2_pooling :
    let m : Menu := ⟨1, 1, 1, 1⟩
    FeasibleMenu 1 2 m ∧ m.qL = m.qH := by
  norm_num [FeasibleMenu, IndividuallyRational, IncentiveCompatible, utility]

/-- Exercise 9.3 (break): reversed qualities are compatible with equal types but not
with strict type order, even though both types are willing to participate in each case. -/
theorem exercise09_3_reversedQualities :
    let m : Menu := ⟨2, 2, 1, 1⟩
    m.qH < m.qL ∧ FeasibleMenu 1 1 m ∧
      IndividuallyRational 1 2 m ∧ ¬ IncentiveCompatible 1 2 m := by
  dsimp only
  refine ⟨by norm_num, ?_, ?_, ?_⟩
  · norm_num [FeasibleMenu, IndividuallyRational, IncentiveCompatible, utility]
  · norm_num [IndividuallyRational, utility]
  · intro hic
    have h := qL_le_qH_of_incentiveCompatible (by norm_num : (1 : ℝ) < 2) hic
    norm_num at h

/-- Exercise 10.1 (compute): for types 2 and 3 with equal probabilities, the high
buyer earns information rent 1 at the second-best menu. -/
theorem exercise10_1_positiveRent :
    let m := secondBestMenu 2 3 (1 / 2) (1 / 2)
    utility 3 m.qH m.tH = 1 := by
  dsimp only
  rw [secondBestMenu_utility_high]
  norm_num [secondBestMenu]

/-- Exercise 10.2 (prove): when types are 2 and 3 and low quality is 1, low-type
participation and high-type truthful reporting alone force a rent of at least 1. -/
theorem exercise10_2_rentBound {m : Menu} (hq : m.qL = 1)
    (hirL : 0 ≤ utility 2 m.qL m.tL)
    (hicH : utility 3 m.qL m.tL ≤ utility 3 m.qH m.tH) :
    1 ≤ utility 3 m.qH m.tH := by
  have h := informationRent_le_utility_high hirL hicH
  norm_num [hq] at h
  exact h

/-- Exercise 10.3 (break): removing either low-type participation or high-type truthful
reporting can let the high type earn less than the rent bound, even at low quality 1. -/
theorem exercise10_3_missingConstraint :
    let noIR : Menu := ⟨1, 3, 2, 6⟩
    let noIC : Menu := ⟨1, 2, 2, 6⟩
    IncentiveCompatible 2 3 noIR ∧ ¬ IndividuallyRational 2 3 noIR ∧
      utility 3 noIR.qH noIR.tH < 1 ∧
      IndividuallyRational 2 3 noIC ∧ ¬ IncentiveCompatible 2 3 noIC ∧
      utility 3 noIC.qH noIC.tH < 1 := by
  norm_num [IncentiveCompatible, IndividuallyRational, utility]

/-- Exercise 10.4 (boundary): for types 1 and 2 with equal probabilities, both the
low quantity and the high buyer's information rent vanish. -/
theorem exercise10_4_zeroRent :
    let m := secondBestMenu 1 2 (1 / 2) (1 / 2)
    m.qL = 0 ∧ utility 2 m.qH m.tH = 0 := by
  dsimp only
  rw [secondBestMenu_utility_high]
  norm_num [secondBestMenu]

/-- Exercise 11.1 (compute): for types 2 and 3 with equal probabilities, the
contracts are `(1, 2)` and `(3, 8)`, and the expected seller profit is `5 / 2`. -/
theorem exercise11_1_menuEntries :
    let m := secondBestMenu 2 3 (1 / 2) (1 / 2)
    m.qL = 1 ∧ m.tL = 2 ∧ m.qH = 3 ∧ m.tH = 8 ∧
      sellerProfit (1 / 2) (1 / 2) m = 5 / 2 := by
  norm_num [secondBestMenu, sellerProfit]

/-- Exercise 11.2 (prove): for types 2 and 3 with equal probabilities, the candidate is
feasible and no feasible menu earns more than `5 / 2`. -/
theorem exercise11_2_globalProfitBound :
    FeasibleMenu 2 3 (secondBestMenu 2 3 (1 / 2) (1 / 2)) ∧
      ∀ m : Menu, FeasibleMenu 2 3 m → sellerProfit (1 / 2) (1 / 2) m ≤ 5 / 2 := by
  have h := secondBestMenu_optimal (θL := 2) (θH := 3) (pL := 1 / 2) (pH := 1 / 2)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  refine ⟨h.1, fun m hm => ?_⟩
  simpa only [exercise11_1_menuEntries.2.2.2.2] using h.2 m hm

/-- Exercise 11.3 (break): for types 2 and 3 with equal probabilities, selling quality 3 only
to the high type at price 9 is feasible but earns `9 / 4`, below the candidate's `5 / 2`. -/
theorem exercise11_3_feasibleButSuboptimal :
    let m : Menu := ⟨0, 0, 3, 9⟩
    FeasibleMenu 2 3 m ∧ sellerProfit (1 / 2) (1 / 2) m = 9 / 4 ∧
      sellerProfit (1 / 2) (1 / 2) m <
        sellerProfit (1 / 2) (1 / 2) (secondBestMenu 2 3 (1 / 2) (1 / 2)) := by
  dsimp only
  rw [exercise11_1_menuEntries.2.2.2.2]
  norm_num [FeasibleMenu, IndividuallyRational, IncentiveCompatible, utility, sellerProfit]

/-- Exercise 11.4 (boundary): for types 1 and 2 with equal probabilities, the region condition
holds with equality. The candidate has zero low quality and achieves maximum seller profit 1. -/
theorem exercise11_4_optimalAtEquality :
    let m := secondBestMenu 1 2 (1 / 2) (1 / 2)
    (1 / 2 : ℝ) * (2 - 1) = (1 / 2) * 1 ∧ m.qL = 0 ∧ FeasibleMenu 1 2 m ∧
      sellerProfit (1 / 2) (1 / 2) m = 1 ∧
      ∀ n : Menu, FeasibleMenu 1 2 n → sellerProfit (1 / 2) (1 / 2) n ≤ 1 := by
  dsimp only
  have hEq : (1 / 2 : ℝ) * (2 - 1) = (1 / 2) * 1 := by norm_num
  have h := secondBestMenu_optimal (θL := 1) (θH := 2) (pL := 1 / 2) (pH := 1 / 2)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) hEq.le
  have hProfit : sellerProfit (1 / 2) (1 / 2) (secondBestMenu 1 2 (1 / 2) (1 / 2)) = 1 := by
    norm_num [sellerProfit, secondBestMenu]
  refine ⟨hEq, exercise10_4_zeroRent.1, h.1, hProfit, fun n hn => ?_⟩
  simpa only [hProfit] using h.2 n hn

/-- Exercise 11.5 (break): outside the parameter region the untruncated formula
can return a negative low quality, and its menu is then not feasible. -/
theorem exercise11_5_outsideRegion :
    let m := secondBestMenu 1 3 (1 / 2) (1 / 2)
    m.qL = -1 ∧ ¬ FeasibleMenu 1 3 m := by
  dsimp only
  refine ⟨by norm_num [secondBestMenu], fun hm => ?_⟩
  have h := (secondBestMenu_qL_neg_iff (by norm_num : (0 : ℝ) < 1 / 2)).mpr
    (by norm_num : (1 / 2 : ℝ) * 1 < (1 / 2) * (3 - 1))
  exact (not_le_of_gt h) hm.1

end MathlibExt.Economics.Screening.Exercises
