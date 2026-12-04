/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Domains.Economics.MechanismDesign.TwoValueBuyerCertificate
meta import Domains.Economics.MechanismDesign.TwoValueBuyerCertificate
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.NormNum

/-!
# Course exercises: the two-value buyer (weeks 2, 11 and 12)

Supplementary kernel-checked solutions for exercises of the automated-mechanism-design course
that are not already statements of the capstone modules: the monotonicity and payment sandwich
of week 2, the participation-without-incentives example of week 2, the general two-type bound of
week 11, and the optimal-dual family, a corrupted incentive row and dual non-uniqueness of
week 12.
-/

@[expose] public section

namespace DomainsTest.Economics.MechanismDesign.CourseExercisesCapstone

open MathlibExt.Economics.Screening MathlibExt.Economics.TwoValueBuyer
open MathlibExt.Economics.TwoValueBuyerCertificate
open MathlibExt.GameTheory.MechanismDesign.SingleBuyerLP

/-- **Exercise 2.2 (monotonicity).** Both cross incentive inequalities force `q_L ≤ q_H`. -/
theorem ex2_2_monotone (m : Menu) (hic : IncentiveCompatible 1 3 m) : m.qL ≤ m.qH := by
  obtain ⟨h1, h2⟩ := hic
  simp only [utility] at h1 h2
  linarith

/-- **Exercise 2.2 (payment sandwich).** `q_H - q_L ≤ t_H - t_L ≤ 3 (q_H - q_L)`. -/
theorem ex2_2_sandwich (m : Menu) (hic : IncentiveCompatible 1 3 m) :
    m.qH - m.qL ≤ m.tH - m.tL ∧ m.tH - m.tL ≤ 3 * (m.qH - m.qL) := by
  obtain ⟨h1, h2⟩ := hic
  simp only [utility] at h1 h2
  constructor <;> linarith

/-- The menu `(1, 0; 1, 3)` of Exercise 2.3. -/
def irNotIC : Menu := ⟨1, 0, 1, 3⟩

/-- **Exercise 2.3.** `(1, 0; 1, 3)` is individually rational, the high type gains `3` by
reporting low, so the menu is not incentive compatible. -/
theorem ex2_3 : IndividuallyRational 1 3 irNotIC ∧ utility 3 irNotIC.qL irNotIC.tL = 3 ∧
    utility 3 irNotIC.qH irNotIC.tH = 0 ∧ ¬ IncentiveCompatible 1 3 irNotIC := by
  simp only [IndividuallyRational, IncentiveCompatible, utility, irNotIC]
  norm_num

/-- **Week 11 independent problem (bound).** For values `0 ≤ θL < θH`, equally likely, every
probability menu satisfying low participation and the high-to-low incentive constraint earns at
most `max (θH / 2) θL`; the derivation is low IR twice and the incentive row once. -/
theorem ex11_indep_le (θL θH : ℝ) (h0 : 0 ≤ θL) (hlt : θL < θH) (m : Menu)
    (hm : ProbabilityMenu m) (hir : 0 ≤ utility θL m.qL m.tL)
    (hic : utility θH m.qL m.tL ≤ utility θH m.qH m.tH) :
    revenue m ≤ max (θH / 2) θL := by
  obtain ⟨hqL0, hqL1, -, hqH1⟩ := hm
  simp only [utility] at hir hic
  have hθH : 0 < θH := lt_of_le_of_lt h0 hlt
  have hA : θH * m.qH ≤ θH := mul_le_of_le_one_right hθH.le hqH1
  unfold revenue revenueAt
  rcases le_total (2 * θL) θH with h | h
  · have hB : (2 * θL - θH) * m.qL ≤ 0 := mul_nonpos_of_nonpos_of_nonneg (by linarith) hqL0
    have : 1 / 2 * m.tL + 1 / 2 * m.tH ≤ θH / 2 := by nlinarith
    exact this.trans (le_max_left _ _)
  · have hB : (2 * θL - θH) * m.qL ≤ 2 * θL - θH := mul_le_of_le_one_right (by linarith) hqL1
    have : 1 / 2 * m.tL + 1 / 2 * m.tH ≤ θL := by nlinarith
    exact this.trans (le_max_right _ _)

/-- **Week 11 independent problem (attainment).** Price `θH` earns `θH / 2` and price `θL`
earns `θL`; both are individually rational and incentive compatible. -/
theorem ex11_indep_attained (θL θH : ℝ) (_h0 : 0 ≤ θL) (hlt : θL < θH) :
    (IndividuallyRational θL θH ⟨0, 0, 1, θH⟩ ∧ IncentiveCompatible θL θH ⟨0, 0, 1, θH⟩ ∧
      revenue ⟨0, 0, 1, θH⟩ = θH / 2) ∧
    (IndividuallyRational θL θH ⟨1, θL, 1, θL⟩ ∧ IncentiveCompatible θL θH ⟨1, θL, 1, θL⟩ ∧
      revenue ⟨1, θL, 1, θL⟩ = θL) := by
  simp only [IndividuallyRational, IncentiveCompatible, utility, revenue, revenueAt]
  refine ⟨⟨⟨?_, ?_⟩, ⟨?_, ?_⟩, ?_⟩, ⟨⟨?_, ?_⟩, ⟨?_, ?_⟩, ?_⟩⟩ <;> linarith

/-- The optimal dual at incentive weight `s`: `1/2 + s` on low participation, `1/2 - s` on high
participation, `s` on the high type's row against reporting low, `3/2` on the high allocation
bound. -/
def dualAt (s : ℚ) : Fin (numRows 2) → ℚ :=
  dualQ ![0, 3 / 2] ![1 / 2 + s, 1 / 2 - s] ![![0, 0], ![s, 0]]

/-- **Exercise 12.5 (upper endpoint).** At `s = 1/2` the family member is the capstone dual. -/
theorem ex12_5_endpoint_half : dualAt (1 / 2) = dualThree := by decide +kernel

/-- **Exercise 12.5 (lower endpoint, interior point).** `s = 1/4` and `s = 1/3` are accepted
at gap `0` with the posted price `3`. -/
theorem ex12_5_quarter : checks values prior primalThree (dualAt (1 / 4)) 0 = true := by
  decide +kernel

theorem ex12_5_interior : checks values prior primalThree (dualAt (1 / 3)) 0 = true := by
  decide +kernel

/-- **Exercise 12.5 (non-uniqueness).** Two different duals certify the same optimum. -/
theorem ex12_5_not_unique :
    dualAt (1 / 4) ≠ dualThree ∧ checks values prior primalThree (dualAt (1 / 4)) 0 = true ∧
      checks values prior primalThree dualThree 0 = true :=
  ⟨by decide +kernel, ex12_5_quarter, certificate_accepted⟩

/-- **Exercise 12.5 (below the family).** At `s = 1/5` the low allocation bound needs weight
`1/10`; the pair then has gap `1/10`, so it is rejected at `0` and accepted at `1/10`. -/
theorem ex12_5_below :
    checks values prior primalThree (dualAt (1 / 5)) 0 = false ∧
      checks values prior primalThree
        (dualQ ![1 / 10, 3 / 2] ![7 / 10, 3 / 10] ![![0, 0], ![1 / 5, 0]]) 0 = false ∧
      checks values prior primalThree
        (dualQ ![1 / 10, 3 / 2] ![7 / 10, 3 / 10] ![![0, 0], ![1 / 5, 0]]) (1 / 10) = true := by
  decide +kernel

/-- **Exercise 12.2 (corrupted incentive row).** Same primal; the dual with the weight on the
high-to-low incentive row set to `0` is rejected (the high charge column is uncovered). -/
theorem ex12_2_corrupted_ic :
    checks values prior primalThree (dualQ ![0, 3 / 2] ![1, 0] ![![0, 0], ![0, 0]]) 0 = false := by
  decide +kernel

end DomainsTest.Economics.MechanismDesign.CourseExercisesCapstone
