/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Domains.Economics.Screening
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

/-!
# Selling one item to a buyer with value 1 or 3

A seller offers one indivisible item to a buyer whose value is `1` (low) or `3` (high), each
with probability `1 / 2`. A menu `(q_L, t_L; q_H, t_H)` of the screening model
`MathlibExt.Economics.Screening.Menu` gives each type a probability of sale `q ∈ [0, 1]` and
a signed expected charge `t`; the buyer's utility is `MathlibExt.Economics.Screening.utility`,
and participation and truth-telling are
`MathlibExt.Economics.Screening.IndividuallyRational 1 3` and
`MathlibExt.Economics.Screening.IncentiveCompatible 1 3`.

For every individually rational, incentive-compatible menu with probabilities in `[0, 1]` and
arbitrary real charges, the low type's
participation constraint and the high type's incentive constraint give
`t_L + t_H ≤ 3 q_H - q_L ≤ 3`, so the expected charge is at most `3 / 2`. Posting the price `3`,
the menu `(0, 0; 1, 3)`, attains it. Charging each type its value, the menu `(1, 1; 1, 3)`, is
individually rational but not incentive compatible: the high type gains `2` by reporting low.
When the high type has probability `1 / 4` instead, the price `1` earns `1` and the price `3`
earns `3 / 4`; this compares two posted prices only.

## Main results

* `TwoValueBuyer.charge_sum_le`: `t_L + t_H ≤ 3 q_H - q_L` from low participation and high
  incentive compatibility.
* `TwoValueBuyer.revenue_le`: with equally likely values `1` and `3`, every individually rational,
  incentive-compatible probability menu earns at most `3 / 2`.
* `TwoValueBuyer.postedThree_optimal`: for those equally likely values, price `3` is individually
  rational and incentive compatible and attains the bound.
* `TwoValueBuyer.fullExtraction_individuallyRational`,
  `TwoValueBuyer.fullExtraction_not_incentiveCompatible`: charging each type its value is
  rational for both types but manipulable.

## References

* V. Conitzer and T. Sandholm, *Automated mechanism design: complexity results stemming from
  the single-agent setting*, Proc. ICEC (2003), §§2–3.
* P. Bolton and M. Dewatripont, *Contract Theory*, MIT Press (2005), §2.1.
-/

@[expose] public section

namespace MathlibExt.Economics.TwoValueBuyer

open MathlibExt.Economics.Screening

/-- Every contract of the menu is a probability of sale. -/
def ProbabilityMenu (m : Menu) : Prop :=
  0 ≤ m.qL ∧ m.qL ≤ 1 ∧ 0 ≤ m.qH ∧ m.qH ≤ 1

/-- Weighted charge `p_L t_L + p_H t_H`. It is expected revenue when both weights are
nonnegative and sum to one. -/
def revenueAt (pL pH : ℝ) (m : Menu) : ℝ :=
  pL * m.tL + pH * m.tH

/-- Expected charge under equally likely types. -/
noncomputable def revenue (m : Menu) : ℝ :=
  revenueAt (1 / 2) (1 / 2) m

/-- For values `1` and `3`, low participation and high-to-low incentive compatibility imply
`t_L + t_H ≤ 3 q_H - q_L` for arbitrary real quantities and charges. No prior is needed. -/
theorem charge_sum_le (m : Menu) (hir : 0 ≤ utility 1 m.qL m.tL)
    (hic : utility 3 m.qL m.tL ≤ utility 3 m.qH m.tH) : m.tL + m.tH ≤ 3 * m.qH - m.qL := by
  simp only [utility] at hir hic
  linarith

/-- **Second inequality.** For probabilities, `3 q_H - q_L ≤ 3`. -/
theorem three_mul_sub_le (m : Menu) (hqL : 0 ≤ m.qL) (hqH : m.qH ≤ 1) :
    3 * m.qH - m.qL ≤ 3 := by
  linarith

/-- With values `1` and `3` each having probability `1/2`, every individually rational,
incentive-compatible menu with sale probabilities in `[0, 1]` and arbitrary real charges earns
at most `3/2`. Only low participation and high-to-low incentive compatibility are used. -/
theorem revenue_le (m : Menu) (hm : ProbabilityMenu m) (hir : IndividuallyRational 1 3 m)
    (hic : IncentiveCompatible 1 3 m) : revenue m ≤ 3 / 2 := by
  have h1 := charge_sum_le m hir.1 hic.1
  have h2 := three_mul_sub_le m hm.1 hm.2.2.2
  simp only [revenue, revenueAt]
  linarith

/-- The posted price `3`: the low type buys nothing and pays nothing, the high type buys for
`3`. -/
def postedThree : Menu where
  qL := 0
  tL := 0
  qH := 1
  tH := 3

/-- The four utilities of the posted price `3`: own contracts `0` and `0`, high type reporting
low `0`, low type reporting high `-2`. -/
theorem postedThree_utilities :
    utility 1 postedThree.qL postedThree.tL = 0 ∧ utility 3 postedThree.qH postedThree.tH = 0 ∧
      utility 3 postedThree.qL postedThree.tL = 0 ∧
        utility 1 postedThree.qH postedThree.tH = -2 := by
  simp only [utility, postedThree]
  norm_num

/-- The posted price `3` sells with probabilities in `[0, 1]`. -/
theorem postedThree_probabilityMenu : ProbabilityMenu postedThree := by
  simp only [ProbabilityMenu, postedThree]
  norm_num

/-- The posted price `3` is individually rational. -/
theorem postedThree_individuallyRational : IndividuallyRational 1 3 postedThree := by
  obtain ⟨h1, h2, -, -⟩ := postedThree_utilities
  exact ⟨h1.ge, h2.ge⟩

/-- The posted price `3` is incentive compatible. -/
theorem postedThree_incentiveCompatible : IncentiveCompatible 1 3 postedThree := by
  obtain ⟨h1, h2, h3, h4⟩ := postedThree_utilities
  refine ⟨?_, ?_⟩ <;> linarith

/-- With values `1` and `3` each having probability `1/2`, posting price `3` earns `3/2`. -/
theorem postedThree_revenue : revenue postedThree = 3 / 2 := by
  simp only [revenue, revenueAt, postedThree]
  norm_num

/-- With equally likely values `1` and `3`, posting price `3` is individually rational and
incentive compatible. No individually rational, incentive-compatible menu with sale probabilities
in `[0, 1]` and arbitrary real charges earns more. -/
theorem postedThree_optimal :
    IndividuallyRational 1 3 postedThree ∧ IncentiveCompatible 1 3 postedThree ∧
      ∀ m : Menu, ProbabilityMenu m → IndividuallyRational 1 3 m → IncentiveCompatible 1 3 m →
        revenue m ≤ revenue postedThree := by
  refine ⟨postedThree_individuallyRational, postedThree_incentiveCompatible,
    fun m hm hir hic => ?_⟩
  rw [postedThree_revenue]
  exact revenue_le m hm hir hic

/-- Full extraction: each type receives the item and pays its value. -/
def fullExtraction : Menu where
  qL := 1
  tL := 1
  qH := 1
  tH := 3

/-- Full extraction sells with probabilities in `[0, 1]`. -/
theorem fullExtraction_probabilityMenu : ProbabilityMenu fullExtraction := by
  simp only [ProbabilityMenu, fullExtraction]
  norm_num

/-- Full extraction is individually rational: both types get utility `0`. -/
theorem fullExtraction_individuallyRational : IndividuallyRational 1 3 fullExtraction := by
  simp only [IndividuallyRational, utility, fullExtraction]
  norm_num

/-- The high type gets `0` truthfully and `2` by reporting low under full extraction. -/
theorem fullExtraction_high_deviation :
    utility 3 fullExtraction.qH fullExtraction.tH = 0 ∧
      utility 3 fullExtraction.qL fullExtraction.tL = 2 := by
  simp only [utility, fullExtraction]
  norm_num

/-- Full extraction is not incentive compatible. -/
theorem fullExtraction_not_incentiveCompatible : ¬ IncentiveCompatible 1 3 fullExtraction := by
  rintro ⟨h, -⟩
  obtain ⟨h1, h2⟩ := fullExtraction_high_deviation
  linarith

/-- With equally likely values `1` and `3`, full extraction earns `2`. It fails incentive
compatibility and hence is not subject to the feasible-menu bound of `3/2`. -/
theorem fullExtraction_revenue : revenue fullExtraction = 2 := by
  simp only [revenue, revenueAt, fullExtraction]
  norm_num

/-- The posted price `1`: both types buy for `1`. -/
def postedOne : Menu where
  qL := 1
  tL := 1
  qH := 1
  tH := 1

/-- The posted price `1` is individually rational and incentive compatible. -/
theorem postedOne_individuallyRational_incentiveCompatible :
    IndividuallyRational 1 3 postedOne ∧ IncentiveCompatible 1 3 postedOne := by
  simp only [IndividuallyRational, IncentiveCompatible, utility, postedOne]
  norm_num

/-- **Exercise.** With the high type at probability `1 / 4`, the price `1` earns `1` and the
price `3` earns `3 / 4`. This compares two posted prices, not all menus. -/
theorem revenueAt_quarter :
    revenueAt (3 / 4) (1 / 4) postedOne = 1 ∧ revenueAt (3 / 4) (1 / 4) postedThree = 3 / 4 := by
  simp only [revenueAt, postedOne, postedThree]
  norm_num

end MathlibExt.Economics.TwoValueBuyer
