/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.GameTheory.MechanismDesign.LotteryRevenueGap
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

namespace MathlibExtTest.GameTheory.MechanismDesign.LotteryRevenueGap

open MathlibExt.GameTheory.MechanismDesign.LotteryRevenueGap

/-! ### Worked exercise: masses, choices and payments -/

example : mass (0, 0) = 1 / 36 ∧ mass (0, 1) = 1 / 12 ∧ mass (0, 2) = 1 / 18 ∧
    mass (1, 0) = 1 / 12 ∧ mass (1, 1) = 1 / 4 ∧ mass (1, 2) = 1 / 6 ∧
    mass (2, 0) = 1 / 18 ∧ mass (2, 1) = 1 / 6 ∧ mass (2, 2) = 1 / 9 := by
  norm_num [mass, levelMass]

-- All nine rows of the menu's table: values `(1, 1)` opt out; `(2, 1)` and `(1, 2)` buy a half
-- lottery for `1`; all others buy the bundle for `4`.
example : lotteryAlloc (0, 0) = (0, 0) ∧ lotteryPay (0, 0) = 0 ∧
    lotteryAlloc (1, 0) = (1 / 2, 0) ∧ lotteryPay (1, 0) = 1 ∧
    lotteryAlloc (0, 1) = (0, 1 / 2) ∧ lotteryPay (0, 1) = 1 ∧
    lotteryAlloc (0, 2) = (1, 1) ∧ lotteryPay (0, 2) = 4 ∧
    lotteryAlloc (2, 0) = (1, 1) ∧ lotteryPay (2, 0) = 4 ∧
    lotteryAlloc (1, 1) = (1, 1) ∧ lotteryPay (1, 1) = 4 ∧
    lotteryAlloc (1, 2) = (1, 1) ∧ lotteryPay (1, 2) = 4 ∧
    lotteryAlloc (2, 1) = (1, 1) ∧ lotteryPay (2, 1) = 4 ∧
    lotteryAlloc (2, 2) = (1, 1) ∧ lotteryPay (2, 2) = 4 := by
  norm_num [lotteryAlloc, lotteryPay, choice, Entry.alloc, Entry.price]

-- Values `(1, 4)` are indifferent between half of good 2 and the bundle: the bundle is chosen.
example : entryUtility (0, 2) .halfSecond = entryUtility (0, 2) .bundle ∧
    choice (0, 2) = .bundle := by
  norm_num [entryUtility, value, level, Entry.alloc, Entry.price, choice]

-- Values `(2, 2)` are indifferent among all four entries.
example (e : Entry) : entryUtility (1, 1) e = 0 := by
  cases e <;> norm_num [entryUtility, value, level, Entry.alloc, Entry.price]

example : revenue lotteryPay = 61 / 18 := lottery_revenue

example : (10 : ℝ) / 3 < 61 / 18 := by norm_num

/-! ### Boundary: the tie convention changes revenue -/

/-- Break ties toward the lower price instead. -/
private def lowTie : BuyerType → Entry
  | (0, 2) => .halfSecond
  | (2, 0) => .halfFirst
  | (1, 2) | (2, 1) | (2, 2) => .bundle
  | _ => .optOut

-- The buyer still maximizes utility over the same menu ...
example (t : BuyerType) (e : Entry) : entryUtility t e ≤ entryUtility t (lowTie t) := by
  rcases t with ⟨i, j⟩
  fin_cases i <;> fin_cases j <;> cases e <;>
    norm_num [entryUtility, value, level, lowTie, Entry.alloc, Entry.price]

-- ... but the revenue drops from `61/18` to `17/9`.
example : revenue (fun t ↦ (lowTie t).price) = 17 / 9 := by
  rw [revenue_eq]
  norm_num [lowTie, Entry.price]

-- The seller-favored convention singles out `choice`, so `lowTie` violates it.
example : lowTie (0, 2) ≠ choice (0, 2) := by decide

/-! ### Boundary: one lottery suffices to beat every deterministic mechanism -/

/-- Opt out, half of good 1 for `1`, good 2 for `2`, or both goods for `4`. -/
private noncomputable def oneLotteryAlloc : BuyerType → ℝ × ℝ
  | (0, 0) => (0, 0)
  | (1, 0) => (1 / 2, 0)
  | (0, 1) | (0, 2) => (0, 1)
  | _ => (1, 1)

private def oneLotteryPay : BuyerType → ℝ
  | (0, 0) => 0
  | (1, 0) => 1
  | (0, 1) | (0, 2) => 2
  | _ => 4

private theorem oneLottery_isTruthful : IsTruthful oneLotteryAlloc oneLotteryPay := by
  refine isTruthful_iff.mpr fun t s ↦ ?_
  rcases t with ⟨a, b⟩
  rcases s with ⟨c, d⟩
  fin_cases a <;> fin_cases b <;> fin_cases c <;> fin_cases d <;>
    norm_num [value, level, oneLotteryAlloc, oneLotteryPay]

private theorem oneLottery_isIndividuallyRational :
    IsIndividuallyRational oneLotteryAlloc oneLotteryPay := by
  intro t
  rcases t with ⟨i, j⟩
  fin_cases i <;> fin_cases j <;> norm_num [value, level, oneLotteryAlloc, oneLotteryPay]

private theorem oneLottery_isFeasible : IsFeasible oneLotteryAlloc := by
  intro t
  rcases t with ⟨i, j⟩
  fin_cases i <;> fin_cases j <;> norm_num [oneLotteryAlloc]

private theorem oneLottery_revenue : revenue oneLotteryPay = 121 / 36 := by
  rw [revenue_eq]
  norm_num [oneLotteryPay]

-- Good 2 goes to values `(1, 2)` with probability `1`, so the bound `121/36` of
-- `revenue_le_of_secondGood_integral` is attained.
example : (oneLotteryAlloc (0, 1)).2 = 1 := by norm_num [oneLotteryAlloc]

example : revenue oneLotteryPay ≤ 121 / 36 :=
  revenue_le_of_secondGood_integral oneLottery_isTruthful oneLottery_isIndividuallyRational
    oneLottery_isFeasible (Or.inr (by norm_num [oneLotteryAlloc]))

-- It beats the deterministic optimum `10/3` yet stays below the two-lottery menu.
example : 10 / 3 < revenue oneLotteryPay ∧ revenue oneLotteryPay < revenue lotteryPay := by
  rw [oneLottery_revenue, lottery_revenue]
  norm_num

example : ¬IsDeterministic oneLotteryAlloc := by
  intro h
  rcases (h (1, 0)).1 with h1 | h1 <;> norm_num [oneLotteryAlloc] at h1

/-! ### A deterministic mechanism other than separate sales: the bundle at price `4` -/

private noncomputable def bundleAlloc (t : BuyerType) : ℝ × ℝ :=
  if 4 ≤ level t.1 + level t.2 then (1, 1) else (0, 0)

private noncomputable def bundlePay (t : BuyerType) : ℝ :=
  if 4 ≤ level t.1 + level t.2 then 4 else 0

private theorem bundle_isTruthful : IsTruthful bundleAlloc bundlePay := by
  refine isTruthful_iff.mpr fun t s ↦ ?_
  rcases t with ⟨a, b⟩
  rcases s with ⟨c, d⟩
  fin_cases a <;> fin_cases b <;> fin_cases c <;> fin_cases d <;>
    norm_num [value, level, bundleAlloc, bundlePay]

private theorem bundle_isIndividuallyRational : IsIndividuallyRational bundleAlloc bundlePay := by
  intro t
  rcases t with ⟨i, j⟩
  fin_cases i <;> fin_cases j <;> norm_num [value, level, bundleAlloc, bundlePay]

private theorem bundle_isDeterministic : IsDeterministic bundleAlloc := by
  intro t
  unfold bundleAlloc
  split_ifs <;> norm_num

example : revenue bundlePay = 29 / 9 := by
  rw [revenue_eq]
  norm_num [bundlePay, level]

example : revenue bundlePay < revenue lotteryPay :=
  revenue_lt_of_isDeterministic bundle_isTruthful bundle_isIndividuallyRational
    bundle_isDeterministic

/-! ### Boundary: every hypothesis of the revenue bounds is needed -/

-- The deterministic bound `10/3` fails for feasible lottery mechanisms.
example : ¬∀ (alloc : BuyerType → ℝ × ℝ) (pay : BuyerType → ℝ), IsTruthful alloc pay →
    IsIndividuallyRational alloc pay → IsFeasible alloc → revenue pay ≤ 10 / 3 := by
  intro h
  have := h _ _ lottery_isTruthful lottery_isIndividuallyRational lottery_isFeasible
  rw [lottery_revenue] at this
  norm_num at this

-- Without incentive compatibility: sell both goods and charge the full value.
private def fullValuePay (t : BuyerType) : ℝ := level t.1 + level t.2

example : IsIndividuallyRational (fun _ ↦ (1, 1)) fullValuePay ∧
    IsDeterministic (fun _ ↦ ((1 : ℝ), (1 : ℝ))) ∧ revenue fullValuePay = 5 ∧
    ¬IsTruthful (fun _ ↦ (1, 1)) fullValuePay := by
  refine ⟨fun t ↦ by norm_num [value, fullValuePay], fun _ ↦ by norm_num, ?_, fun h ↦ ?_⟩
  · rw [revenue_eq]
    norm_num [fullValuePay, level]
  · have := isTruthful_iff.mp h (2, 2) (0, 0)
    norm_num [value, level, fullValuePay] at this

-- Without individual rationality: charge everybody `10` for both goods.
example : IsTruthful (fun _ ↦ (1, 1)) (fun _ ↦ 10) ∧
    IsDeterministic (fun _ ↦ ((1 : ℝ), (1 : ℝ))) ∧ revenue (fun _ ↦ 10) = 10 ∧
    ¬IsIndividuallyRational (fun _ ↦ (1, 1)) (fun _ ↦ 10) := by
  refine ⟨isTruthful_iff.mpr fun _ _ ↦ le_rfl, fun _ ↦ by norm_num, ?_, fun h ↦ ?_⟩
  · rw [revenue_eq]
    norm_num
  · have := h (2, 2)
    norm_num [value, level] at this

-- Without feasibility: doubling the lottery menu keeps the incentives and doubles revenue.
private noncomputable def doubleAlloc (t : BuyerType) : ℝ × ℝ :=
  (2 * (lotteryAlloc t).1, 2 * (lotteryAlloc t).2)

example : IsTruthful doubleAlloc (fun t ↦ 2 * lotteryPay t) ∧
    IsIndividuallyRational doubleAlloc (fun t ↦ 2 * lotteryPay t) ∧
    revenue (fun t ↦ 2 * lotteryPay t) = 61 / 9 ∧ ¬IsFeasible doubleAlloc := by
  have hic := isTruthful_iff.mp lottery_isTruthful
  refine ⟨isTruthful_iff.mpr fun t s ↦ ?_, fun t ↦ ?_, ?_, fun h ↦ ?_⟩
  · have := hic t s
    simp only [value, doubleAlloc] at this ⊢
    linarith
  · have := lottery_isIndividuallyRational t
    simp only [value, doubleAlloc] at this ⊢
    linarith
  · rw [revenue_eq]
    norm_num [lotteryPay, choice, Entry.price]
  · have := (h (2, 2)).2.1
    norm_num [doubleAlloc, lotteryAlloc, choice, Entry.alloc] at this

end MathlibExtTest.GameTheory.MechanismDesign.LotteryRevenueGap
