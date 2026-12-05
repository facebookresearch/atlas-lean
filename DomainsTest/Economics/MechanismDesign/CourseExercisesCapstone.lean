/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Domains.Economics.MechanismDesign.TwoValueBuyerCertificate
meta import Domains.Economics.MechanismDesign.TwoValueBuyerCertificate
public import Mathlib.LinearAlgebra.Matrix.Notation
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Ring
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.NormNum

/-!
# Course exercises: the two-value buyer (weeks 2, 11 and 12)

Supplementary kernel-checked solutions for exercises of the automated-mechanism-design course
that are not already statements of the capstone modules: the monotonicity and payment sandwich
of week 2 for incentive-compatible menus, the participation-without-incentives example of week 2,
the general two-type bound of week 11, and, for equally likely values `1` and `3`, a family of
candidate duals checked at chosen weights, a corrupted incentive row and dual non-uniqueness of
week 12.
-/

@[expose] public section

namespace DomainsTest.Economics.MechanismDesign.CourseExercisesCapstone

open MathlibExt.Economics.Screening MathlibExt.Economics.TwoValueBuyer
open MathlibExt.Economics.TwoValueBuyerCertificate
open Matrix

/-- **Exercise 2.2 (monotonicity).** For an incentive-compatible menu with values `1` and `3`,
the two cross incentive inequalities force `q_L ≤ q_H`. -/
theorem ex2_2_monotone (m : Menu) (hic : IncentiveCompatible 1 3 m) : m.qL ≤ m.qH := by
  obtain ⟨h1, h2⟩ := hic
  simp only [utility] at h1 h2
  linarith

/-- **Exercise 2.2 (payment sandwich).** For an incentive-compatible menu with values `1` and
`3`, `q_H - q_L ≤ t_H - t_L ≤ 3 (q_H - q_L)`. The lower inequality is the low type's incentive
constraint and the upper one the high type's. Participation alone does not give it: the
probability menu `(1/4, 0; 3/4, 0)` is individually rational, but its low type prefers the high
entry and `3/4 - 1/4 ≤ 0` fails. -/
theorem ex2_2_sandwich (m : Menu) (hic : IncentiveCompatible 1 3 m) :
    m.qH - m.qL ≤ m.tH - m.tL ∧ m.tH - m.tL ≤ 3 * (m.qH - m.qL) := by
  obtain ⟨h1, h2⟩ := hic
  simp only [utility] at h1 h2
  constructor <;> linarith

/-- The menu `(1, 0; 1, 3)` of Exercise 2.3. -/
def irNotIC : Menu := ⟨1, 0, 1, 3⟩

/-- **Exercise 2.3.** With values `1` and `3`, the menu `(1, 0; 1, 3)` is individually rational,
but the high type gets `3` by reporting low and `0` by reporting truthfully, so the menu is not
incentive compatible. -/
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

/-- **Week 11 independent problem (attainment).** For values `0 ≤ θL < θH`, equally likely,
posting price `θH` earns `θH / 2` and posting price `θL` earns `θL`; both menus are individually
rational and incentive compatible. The proof uses only `θL ≤ θH`. -/
theorem ex11_indep_attained (θL θH : ℝ) (_h0 : 0 ≤ θL) (hlt : θL < θH) :
    (IndividuallyRational θL θH ⟨0, 0, 1, θH⟩ ∧ IncentiveCompatible θL θH ⟨0, 0, 1, θH⟩ ∧
      revenue ⟨0, 0, 1, θH⟩ = θH / 2) ∧
    (IndividuallyRational θL θH ⟨1, θL, 1, θL⟩ ∧ IncentiveCompatible θL θH ⟨1, θL, 1, θL⟩ ∧
      revenue ⟨1, θL, 1, θL⟩ = θL) := by
  simp only [IndividuallyRational, IncentiveCompatible, utility, revenue, revenueAt]
  refine ⟨⟨⟨?_, ?_⟩, ⟨?_, ?_⟩, ?_⟩, ⟨⟨?_, ?_⟩, ⟨?_, ?_⟩, ?_⟩⟩ <;> linarith

/-- The candidate dual at incentive weight `s`, for equally likely values `1` and `3`: `1/2 + s`
on low participation, `1/2 - s` on high participation, `s` on the high type's row against
reporting low, `3/2` on the high upper normalization row. All lower normalization and unused row
weights are zero. It is defined for every rational `s`, so out-of-range weights can be tested.
With the posted price `3` it passes the equal-prior checker at gap `0` at the checked weights
`s = 1/4`, `1/3` and `1/2` below; no theorem here quantifies over an interval of weights. For
`s < 1/4` the low sale column is not covered (the slack is `2s - 1/2`), and for `s > 1/2` the
high participation weight is negative. -/
def dualAt (s : ℚ) : Fin (FinEnum.card
    (MathlibExt.GameTheory.MechanismDesign.FiniteSynthesisLP.Row T1 (Fin 2))) → ℚ :=
  dual ![0, 3 / 2] 0 ![1 / 2 + s, 1 / 2 - s] ![![0, 0], ![s, 0]]

/-- **Exercise 12.5 (upper endpoint).** At `s = 1/2` the candidate is the capstone dual. -/
theorem ex12_5_endpoint_half : dualAt (1 / 2) = dualThree := by decide +kernel

/-- **Exercise 12.5 (lower endpoint).** At equal prior the candidate at `s = 1/4` passes the
checker with the posted price `3` at gap `0`. -/
theorem ex12_5_quarter : checks prior primalThree (dualAt (1 / 4)) 0 = true := by
  decide +kernel

/-- **Exercise 12.5 (interior point).** At equal prior the candidate at `s = 1/3` passes the
checker with the posted price `3` at gap `0`. -/
theorem ex12_5_interior : checks prior primalThree (dualAt (1 / 3)) 0 = true := by
  decide +kernel

/-- **Exercise 12.5 (non-uniqueness).** At equal prior, two different duals certify the posted
price `3` at gap `0`: the candidate at `s = 1/4` and the capstone dual. -/
theorem ex12_5_not_unique :
    dualAt (1 / 4) ≠ dualThree ∧ checks prior primalThree (dualAt (1 / 4)) 0 = true ∧
      checks prior primalThree dualThree 0 = true :=
  ⟨by decide +kernel, ex12_5_quarter, certificate_accepted⟩

/-- **Exercise 12.5 (below the checked range).** At equal prior the candidate at `s = 1/5` is
rejected at gap `0`: its low sale column is short by `1/10`. Adding weight `1/10` on the low upper
normalization row covers that column; the dual value rises to `8/5` against the primal `3/2`, so
this dual is rejected at gap `0` and accepted at a gap budget of `1/10`. -/
theorem ex12_5_below :
    checks prior primalThree (dualAt (1 / 5)) 0 = false ∧
      checks prior primalThree
        (dual ![1 / 10, 3 / 2] 0 ![7 / 10, 3 / 10] ![![0, 0], ![1 / 5, 0]]) 0 = false ∧
      checks prior primalThree
        (dual ![1 / 10, 3 / 2] 0 ![7 / 10, 3 / 10] ![![0, 0], ![1 / 5, 0]]) (1 / 10) = true := by
  decide +kernel

/-- **Exercise 12.2 (corrupted incentive row).** At equal prior with the posted price `3`, the
dual with the weight on the high type's row against reporting low set to `0` (and low
participation weight `1`) is rejected at gap `0`: the low sale column and the high charge
column are not covered. -/
theorem ex12_2_corrupted_ic :
    checks prior primalThree (dual ![0, 3 / 2] 0 ![1, 0] ![![0, 0], ![0, 0]]) 0 = false := by
  decide +kernel

section ReducedWorksheet

open MathlibExt.Analysis.Convex.RationalLPCertificate

/-- The fixed six-by-six worksheet in exercises 12.6–12.7, not the generic compiler matrix.
Columns are sale probabilities at `L,H`, then the two charge parts for `L` and for `H`.
Rows are the two sale bounds, IR at `L,H`, then deviations `H → L` and `L → H`. -/
def reducedA : Matrix (Fin 6) (Fin 6) ℚ :=
  !![1, 0, 0, 0, 0, 0; 0, 1, 0, 0, 0, 0; -1, 0, 1, -1, 0, 0;
     0, -3, 0, 0, 1, -1; 3, -3, -1, 1, 1, -1; -1, 1, 1, -1, -1, 1]

def reducedB : Fin 6 → ℚ := ![1, 1, 0, 0, 0, 0]
def reducedC : Fin 6 → ℚ := ![0, 0, 1 / 2, -(1 / 2), 1 / 2, -(1 / 2)]
def reducedPriceThree : Fin 6 → ℚ := ![0, 1, 0, 0, 3, 0]
def reducedPriceOne : Fin 6 → ℚ := ![1, 1, 1, 0, 1, 0]
def reducedDual : Fin 6 → ℚ := ![0, 3 / 2, 1, 0, 1 / 2, 0]
def reducedNegative : Fin 6 → ℚ := ![-(1 / 2), 2, 1, 0, 1 / 2, 0]

/-- A real worksheet vector specifies a sale probability and a net charge for each report.
Probability is not assumed merely because the vector has six entries. -/
def reducedMenu (z : Fin 6 → ℝ) : Menu := ⟨z 0, z 2 - z 3, z 1, z 4 - z 5⟩

/-- **Exercise 12.6.** For a nonnegative vector, the six hand-written rows hold exactly when the
sale probabilities are in `[0,1]` and the decoded real menu meets both IR and both cross-IC
constraints. The omitted keep probabilities are `1 - q`; the diagonal IC rows are reflexive. -/
theorem ex12_6_reduced_rows (z : Fin 6 → ℝ) (hz : ∀ i, 0 ≤ z i) :
    (∀ j, ((reducedA.map (fun a : ℚ => (a : ℝ))) *ᵥ z) j ≤ (reducedB j : ℝ)) ↔
      ProbabilityMenu (reducedMenu z) ∧ IndividuallyRational 1 3 (reducedMenu z) ∧
        IncentiveCompatible 1 3 (reducedMenu z) := by
  have rows (j : Fin 6) : ((reducedA.map (fun a : ℚ => (a : ℝ))) *ᵥ z) j =
      ![z 0, z 1, -z 0 + z 2 - z 3, -3 * z 1 + z 4 - z 5,
        3 * z 0 - 3 * z 1 - z 2 + z 3 + z 4 - z 5,
        -z 0 + z 1 + z 2 - z 3 - z 4 + z 5] j := by
    fin_cases j <;> norm_num [reducedA, Matrix.mulVec, dotProduct, Fin.sum_univ_succ] <;> ring
  simp only [rows]
  simp only [ProbabilityMenu, IndividuallyRational, IncentiveCompatible, reducedMenu, utility]
  constructor
  · intro h
    have h0 := h 0; have h1 := h 1; have h2 := h 2; have h3 := h 3
    have h4 := h 4; have h5 := h 5
    norm_num [reducedB] at h0 h1 h2 h3 h4 h5
    exact ⟨⟨hz 0, h0, hz 1, h1⟩, ⟨by linarith, by linarith⟩, by linarith, by linarith⟩
  · rintro ⟨⟨_, h0, _, h1⟩, ⟨h2, h3⟩, h4, h5⟩ j
    fin_cases j <;> norm_num [reducedB] <;> linarith

/-- Once the keep columns have been eliminated, nonnegative complementary probabilities exist
exactly when the two sale probabilities do not exceed one. Their values are forced. -/
theorem ex12_6_keep_elimination (qL qH : ℝ) :
    (∃ kL kH : ℝ, 0 ≤ kL ∧ 0 ≤ kH ∧ qL + kL = 1 ∧ qH + kH = 1) ↔
      qL ≤ 1 ∧ qH ≤ 1 := by
  constructor
  · rintro ⟨kL, kH, hL, hH, eL, eH⟩
    exact ⟨by linarith, by linarith⟩
  · rintro ⟨hL, hH⟩
    exact ⟨1 - qL, 1 - qH, sub_nonneg.mpr hL, sub_nonneg.mpr hH, by ring, by ring⟩

/-- The reduced price-3 primal and the corresponding six row multipliers pass at zero gap;
both objectives equal `3/2`. -/
theorem ex12_6_reduced_certificate :
    checksLPGap 6 6 reducedA reducedB reducedC reducedPriceThree reducedDual 0 = true ∧
      dotProduct reducedC reducedPriceThree = 3 / 2 ∧ dotProduct reducedB reducedDual = 3 / 2 := by
  decide +kernel

/-- **Exercise 12.7(a).** Price one is primal feasible, has gap `1/2` against the stated dual,
and is rejected at zero gap but accepted at a gap budget of `1/2`. -/
theorem ex12_7_reduced_gap :
    (∀ i, 0 ≤ reducedPriceOne i) ∧ (∀ j, (reducedA *ᵥ reducedPriceOne) j ≤ reducedB j) ∧
      dotProduct reducedB reducedDual - dotProduct reducedC reducedPriceOne = 1 / 2 ∧
      checksLPGap 6 6 reducedA reducedB reducedC reducedPriceOne reducedDual 0 = false ∧
      checksLPGap 6 6 reducedA reducedB reducedC reducedPriceOne reducedDual (1 / 2) = true := by
  decide +kernel

/-- **Exercise 12.7(b).** The negative low-bound multiplier is invalid despite covering every
column and giving the correct dual value. The checker rejects that certificate. -/
theorem ex12_7_reduced_negative :
    reducedNegative 0 = -(1 / 2) ∧
      (∀ i, reducedC i ≤ (reducedA.transpose *ᵥ reducedNegative) i) ∧
      dotProduct reducedB reducedNegative = 3 / 2 ∧
      checksLPGap 6 6 reducedA reducedB reducedC reducedPriceThree reducedNegative 0 = false := by
  decide +kernel

end ReducedWorksheet

end DomainsTest.Economics.MechanismDesign.CourseExercisesCapstone
