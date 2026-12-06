/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.GameTheory.MechanismDesign.TaxationPrinciple
public import Mathlib.Algebra.BigOperators.Fin
public import Mathlib.Order.Bounds.Defs
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.NormNum

@[expose] public section

/-! # Lotteries strictly raise revenue for two i.i.d. goods

One seller, one buyer with additive quasilinear utility, and two goods whose values are
independent and identically distributed, each equal to `1`, `2` or `4` with probabilities
`1/6`, `1/2` and `1/3`. A direct mechanism assigns to each reported type a pair of allocation
probabilities in `[0, 1]` and a payment to the seller; the buyer may always opt out, which
gives utility zero.

We prove that the menu

* opt out, `(0, 0)` for price `0`;
* half of good 1, `(1/2, 0)` for price `1`;
* half of good 2, `(0, 1/2)` for price `1`;
* both goods, `(1, 1)` for price `4`,

with utility-maximizing choice and ties broken toward the higher price, is dominant-strategy
incentive compatible (via the taxation principle), individually rational and feasible, and
earns expected revenue `61/18` (`lottery_revenue`). It is optimal among all incentive
compatible, individually rational, feasible mechanisms (`revenue_le_of_isTruthful`), with the
weighted sum of constraints used in the source as the certificate.

Every deterministic incentive compatible and individually rational mechanism earns at most
`10/3` (`revenue_le_of_isDeterministic`), so strictly less than `61/18`
(`revenue_lt_of_isDeterministic`), and selling the goods separately at price `2` attains
`10/3` (`deterministicRevenue_isGreatest`). The bound is proved by linear certificates on the
incentive and participation constraints after splitting on two allocation coordinates only:
for incentive compatible, individually rational, feasible mechanisms it already holds when
merely good 2 for the buyer with values `(1, 2)` (levels `(0, 1)`) and good 1 for the buyer
with values `(2, 1)` (levels `(1, 0)`) are allocated with probability `0` or `1`
(`revenue_le_of_secondGood_firstGood_integral`). Integrality of the first of these
coordinates alone already bounds revenue by `121/36 < 61/18`
(`revenue_le_of_secondGood_integral`), and allocating that good with probability `0` bounds it
by `119/36` (`revenue_le_of_secondGood_eq_zero`).

The comparison is with all deterministic mechanisms, not only with selling separately or as a
bundle. Uniqueness of the optimal mechanism, also claimed in the source, is not formalized
here.

## Main results

* `lottery_isTruthful`, `lottery_isIndividuallyRational`, `lottery_isFeasible`,
  `lottery_revenue`
* `revenue_le_of_isTruthful`, `optimalRevenue_isGreatest`
* `revenue_le_of_secondGood_eq_zero`, `revenue_le_of_secondGood_integral`,
  `revenue_le_of_secondGood_firstGood_integral`
* `revenue_le_of_isDeterministic`, `revenue_lt_of_isDeterministic`,
  `deterministicRevenue_isGreatest`

## References

* S. Hart and P. J. Reny, "Maximal revenue with multiple goods: Nonmonotonicity and other
  observations", *Theoretical Economics* 10 (2015), 893–922, §3.2, Example 4 and
  Proposition 12 with Table 6 (pp. 912–913). In the 2012 working-paper version this is §4.2,
  Example E4 and Proposition 9.
* N. Nisan, "Introduction to mechanism design (for computer scientists)", *Algorithmic Game
  Theory*, Cambridge University Press, 2007, §9.5.1, Proposition 9.27 (the taxation principle).
-/

namespace MathlibExt.GameTheory.MechanismDesign.LotteryRevenueGap

open Taxation

/-- A buyer type: the value levels of good 1 and good 2. -/
abbrev BuyerType := Fin 3 × Fin 3

/-- The value of a level: `1`, `2` and `4`. -/
def level : Fin 3 → ℝ
  | 0 => 1
  | 1 => 2
  | 2 => 4

/-- The probability of a level: `1/6`, `1/2` and `1/3`. -/
noncomputable def levelMass : Fin 3 → ℝ
  | 0 => 1 / 6
  | 1 => 1 / 2
  | 2 => 1 / 3

/-- The prior on types: the two levels are independent with law `levelMass` each. -/
noncomputable def mass (t : BuyerType) : ℝ := levelMass t.1 * levelMass t.2

/-- The additive value of receiving good 1 with probability `q.1` and good 2 with
probability `q.2`. -/
def value (t : BuyerType) (q : ℝ × ℝ) : ℝ := level t.1 * q.1 + level t.2 * q.2

/-- The buyer's valuation in the general quasilinear framework, whose single agent is
indexed by `Unit`. -/
def buyerValue : Unit → BuyerType → ℝ × ℝ → ℝ := fun _ ↦ value

/-- The one-buyer direct mechanism with allocation probabilities `alloc` and payments `pay`,
as a direct mechanism of the general framework: a report profile yields the allocation of
the buyer's report and the payment vector. -/
def directOutcome (alloc : BuyerType → ℝ × ℝ) (pay : BuyerType → ℝ) (b : Unit → BuyerType) :
    (ℝ × ℝ) × (Unit → ℝ) :=
  (alloc (b ()), fun _ ↦ pay (b ()))

/-- Dominant-strategy incentive compatibility of `(alloc, pay)`, for the quasilinear utility
of the taxation principle. -/
def IsTruthful (alloc : BuyerType → ℝ × ℝ) (pay : BuyerType → ℝ) : Prop :=
  IsDominantStrategyIncentiveCompatible (quasilinearUtility buyerValue) (directOutcome alloc pay)

/-- Individual rationality: truthful reporting gives nonnegative expected utility, the utility
of opting out. -/
def IsIndividuallyRational (alloc : BuyerType → ℝ × ℝ) (pay : BuyerType → ℝ) : Prop :=
  ∀ t, 0 ≤ value t (alloc t) - pay t

/-- Feasibility: each good is allocated with a probability in `[0, 1]`. -/
def IsFeasible (alloc : BuyerType → ℝ × ℝ) : Prop :=
  ∀ t, 0 ≤ (alloc t).1 ∧ (alloc t).1 ≤ 1 ∧ 0 ≤ (alloc t).2 ∧ (alloc t).2 ≤ 1

/-- Determinism: each good is allocated with probability `0` or `1`. -/
def IsDeterministic (alloc : BuyerType → ℝ × ℝ) : Prop :=
  ∀ t, ((alloc t).1 = 0 ∨ (alloc t).1 = 1) ∧ ((alloc t).2 = 0 ∨ (alloc t).2 = 1)

/-- Expected revenue under the prior. -/
noncomputable def revenue (pay : BuyerType → ℝ) : ℝ := ∑ t, mass t * pay t

theorem mass_nonneg (t : BuyerType) : 0 ≤ mass t := by
  rcases t with ⟨i, j⟩
  fin_cases i <;> fin_cases j <;> norm_num [mass, levelMass]

theorem sum_mass : ∑ t, mass t = 1 := by
  simp only [Fintype.sum_prod_type, Fin.sum_univ_three, mass, levelMass]
  norm_num

/-- Expected revenue as an explicit weighted sum over the nine types. -/
theorem revenue_eq (pay : BuyerType → ℝ) :
    revenue pay = 1 / 36 * pay (0, 0) + 1 / 12 * pay (0, 1) + 1 / 18 * pay (0, 2) +
      1 / 12 * pay (1, 0) + 1 / 4 * pay (1, 1) + 1 / 6 * pay (1, 2) + 1 / 18 * pay (2, 0) +
      1 / 6 * pay (2, 1) + 1 / 9 * pay (2, 2) := by
  simp only [revenue, Fintype.sum_prod_type, Fin.sum_univ_three, mass, levelMass]
  ring

/-- Truthfulness in the general framework is the family of pairwise incentive constraints. -/
theorem isTruthful_iff {alloc : BuyerType → ℝ × ℝ} {pay : BuyerType → ℝ} :
    IsTruthful alloc pay ↔ ∀ t s, value t (alloc s) - pay s ≤ value t (alloc t) - pay t := by
  constructor
  · intro h t s
    simpa [IsTruthful, directOutcome, quasilinearUtility, buyerValue] using
      h () (fun _ ↦ t) s
  · intro h i θ s
    cases i
    simpa [directOutcome, quasilinearUtility, buyerValue] using h (θ ()) s

theorem IsDeterministic.isFeasible {alloc : BuyerType → ℝ × ℝ} (h : IsDeterministic alloc) :
    IsFeasible alloc := by
  intro t
  rcases h t with ⟨h1 | h1, h2 | h2⟩ <;> norm_num [h1, h2]

/-! ### The lottery menu -/

/-- The entries of the menu. -/
inductive Entry
  /-- Receive nothing and pay nothing. -/
  | optOut
  /-- Receive good 1 with probability `1/2` for price `1`. -/
  | halfFirst
  /-- Receive good 2 with probability `1/2` for price `1`. -/
  | halfSecond
  /-- Receive both goods for price `4`. -/
  | bundle
  deriving DecidableEq

namespace Entry

/-- The allocation probabilities of a menu entry. -/
noncomputable def alloc : Entry → ℝ × ℝ
  | optOut => (0, 0)
  | halfFirst => (1 / 2, 0)
  | halfSecond => (0, 1 / 2)
  | bundle => (1, 1)

/-- The price of a menu entry. -/
def price : Entry → ℝ
  | optOut => 0
  | halfFirst => 1
  | halfSecond => 1
  | bundle => 4

end Entry

/-- The buyer's expected utility for a menu entry. -/
noncomputable def entryUtility (t : BuyerType) (e : Entry) : ℝ := value t e.alloc - e.price

/-- The entry chosen by each type (Table 6 of the source). -/
def choice : BuyerType → Entry
  | (0, 0) => .optOut
  | (1, 0) => .halfFirst
  | (0, 1) => .halfSecond
  | _ => .bundle

/-- The chosen entry maximizes the buyer's utility over the menu. -/
theorem entryUtility_le_choice (t : BuyerType) (e : Entry) :
    entryUtility t e ≤ entryUtility t (choice t) := by
  rcases t with ⟨i, j⟩
  fin_cases i <;> fin_cases j <;> cases e <;>
    norm_num [entryUtility, value, level, choice, Entry.alloc, Entry.price]

/-- Ties are broken in the seller's favor: an entry as good for the buyer as the chosen one
is not more expensive. -/
theorem price_le_choice_of_entryUtility_eq (t : BuyerType) (e : Entry)
    (h : entryUtility t e = entryUtility t (choice t)) : e.price ≤ (choice t).price := by
  revert h
  rcases t with ⟨i, j⟩
  fin_cases i <;> fin_cases j <;> cases e <;>
    norm_num [entryUtility, value, level, choice, Entry.alloc, Entry.price]

/-- The convention determines the choice: an entry that maximizes the buyer's utility and,
among maximizers, the price, is the chosen one. -/
theorem eq_choice (t : BuyerType) (e : Entry) (hmax : ∀ e', entryUtility t e' ≤ entryUtility t e)
    (htie : ∀ e', entryUtility t e' = entryUtility t e → e'.price ≤ e.price) :
    e = choice t := by
  have hu : entryUtility t e = entryUtility t (choice t) :=
    le_antisymm (entryUtility_le_choice t e) (hmax (choice t))
  have hp : e.price = (choice t).price :=
    le_antisymm (price_le_choice_of_entryUtility_eq t e hu) (htie (choice t) hu.symm)
  revert hu hp
  rcases t with ⟨i, j⟩
  fin_cases i <;> fin_cases j <;> cases e <;>
    norm_num [entryUtility, value, level, choice, Entry.alloc, Entry.price]

/-- The allocation of the lottery mechanism. -/
noncomputable def lotteryAlloc (t : BuyerType) : ℝ × ℝ := (choice t).alloc

/-- The payment of the lottery mechanism. -/
def lotteryPay (t : BuyerType) : ℝ := (choice t).price

/-- With the menu entries as outcomes, the lottery mechanism satisfies the menu condition of
the taxation principle, with the entry prices as outcome prices. -/
theorem lottery_hasTaxationMenus :
    HasTaxationMenus (fun (_ : Unit) t (e : Entry) ↦ value t e.alloc) (fun b ↦ choice (b ()))
      (fun b _ ↦ (choice (b ())).price) := by
  intro i others
  cases i
  refine ⟨Entry.price, fun v ↦ ⟨rfl, ?_⟩⟩
  rintro _ ⟨w, rfl⟩
  simpa only [reportProfile_self, entryUtility] using entryUtility_le_choice v (choice w)

/-- The lottery mechanism is dominant-strategy incentive compatible. -/
theorem lottery_isTruthful : IsTruthful lotteryAlloc lotteryPay := by
  -- The taxation principle, applied to the menu condition `lottery_hasTaxationMenus`.
  have h := taxationPrinciple_iff.mpr lottery_hasTaxationMenus
  intro i θ s
  exact h i θ s

theorem lottery_isIndividuallyRational : IsIndividuallyRational lotteryAlloc lotteryPay := by
  intro t
  have h := entryUtility_le_choice t .optOut
  simpa [entryUtility, value, Entry.alloc, Entry.price, lotteryAlloc, lotteryPay] using h

theorem lottery_isFeasible : IsFeasible lotteryAlloc := by
  intro t
  rcases t with ⟨i, j⟩
  fin_cases i <;> fin_cases j <;> norm_num [lotteryAlloc, choice, Entry.alloc]

theorem lottery_not_isDeterministic : ¬IsDeterministic lotteryAlloc := by
  intro h
  rcases (h (1, 0)).1 with h1 | h1 <;> norm_num [lotteryAlloc, choice, Entry.alloc] at h1

/-- **Hart–Reny, Example 4**: the lottery menu earns `61/18`. -/
theorem lottery_revenue : revenue lotteryPay = 61 / 18 := by
  rw [revenue_eq]
  norm_num [lotteryPay, choice, Entry.price]

/-! ### Optimality of the lottery menu -/

/-- Every incentive compatible, individually rational, feasible mechanism earns at most
`61/18`. -/
theorem revenue_le_of_isTruthful {alloc : BuyerType → ℝ × ℝ} {pay : BuyerType → ℝ}
    (hIC : IsTruthful alloc pay) (hIR : IsIndividuallyRational alloc pay)
    (hfeas : IsFeasible alloc) : revenue pay ≤ 61 / 18 := by
  -- The certificate: the sixteen participation and incentive constraints of the proof of
  -- Proposition 12 of the source, with its weights divided by `36`, plus capacity constraints.
  have hic := isTruthful_iff.mp hIC
  have hir : ∀ t, 0 ≤ value t (alloc t) - pay t := hIR
  rw [revenue_eq]
  have ir_00 := hir (0, 0)
  have ir_01 := hir (0, 1)
  have ir_10 := hir (1, 0)
  have ir_11 := hir (1, 1)
  have ic_01_00 := hic (0, 1) (0, 0)
  have ic_10_00 := hic (1, 0) (0, 0)
  have ic_11_01 := hic (1, 1) (0, 1)
  have ic_11_10 := hic (1, 1) (1, 0)
  have ic_02_01 := hic (0, 2) (0, 1)
  have ic_20_10 := hic (2, 0) (1, 0)
  have ic_11_02 := hic (1, 1) (0, 2)
  have ic_11_20 := hic (1, 1) (2, 0)
  have ic_12_11 := hic (1, 2) (1, 1)
  have ic_21_11 := hic (2, 1) (1, 1)
  have ic_22_12 := hic (2, 2) (1, 2)
  have ic_22_21 := hic (2, 2) (2, 1)
  have cap1_02 := (hfeas (0, 2)).2.1
  have cap2_02 := (hfeas (0, 2)).2.2.2
  have cap1_11 := (hfeas (1, 1)).2.1
  have cap2_11 := (hfeas (1, 1)).2.2.2
  have cap1_12 := (hfeas (1, 2)).2.1
  have cap2_12 := (hfeas (1, 2)).2.2.2
  have cap1_20 := (hfeas (2, 0)).2.1
  have cap2_20 := (hfeas (2, 0)).2.2.2
  have cap1_21 := (hfeas (2, 1)).2.1
  have cap2_21 := (hfeas (2, 1)).2.2.2
  have cap1_22 := (hfeas (2, 2)).2.1
  have cap2_22 := (hfeas (2, 2)).2.2.2
  simp only [value, level] at ir_00 ir_01 ir_10 ir_11 ic_01_00 ic_10_00 ic_11_01 ic_11_10 ic_02_01
  simp only [value, level] at ic_20_10 ic_11_02 ic_11_20 ic_12_11 ic_21_11 ic_22_12 ic_22_21
  linear_combination (1/12 : ℝ) * ir_00 + (2/9 : ℝ) * ir_01 + (2/9 : ℝ) * ir_10 +
      (17/36 : ℝ) * ir_11 + (1/36 : ℝ) * ic_01_00 + (1/36 : ℝ) * ic_10_00 + (1/12 : ℝ) * ic_11_01 +
      (1/12 : ℝ) * ic_11_10 + (1/12 : ℝ) * ic_02_01 + (1/12 : ℝ) * ic_20_10 +
      (1/36 : ℝ) * ic_11_02 + (1/36 : ℝ) * ic_11_20 + (2/9 : ℝ) * ic_12_11 + (2/9 : ℝ) * ic_21_11 +
      (1/18 : ℝ) * ic_22_12 + (1/18 : ℝ) * ic_22_21 + (1/36 : ℝ) * cap1_02 + (5/18 : ℝ) * cap2_02 +
      (1/18 : ℝ) * cap1_11 + (1/18 : ℝ) * cap2_11 + (2/9 : ℝ) * cap1_12 + (2/3 : ℝ) * cap2_12 +
      (5/18 : ℝ) * cap1_20 + (1/36 : ℝ) * cap2_20 + (2/3 : ℝ) * cap1_21 + (2/9 : ℝ) * cap2_21 +
      (4/9 : ℝ) * cap1_22 + (4/9 : ℝ) * cap2_22

/-- The optimal revenue over incentive compatible, individually rational, feasible mechanisms
is `61/18`, attained by the lottery menu. -/
theorem optimalRevenue_isGreatest :
    IsGreatest {r | ∃ alloc pay, IsTruthful alloc pay ∧ IsIndividuallyRational alloc pay ∧
      IsFeasible alloc ∧ revenue pay = r} (61 / 18) :=
  ⟨⟨lotteryAlloc, lotteryPay, lottery_isTruthful, lottery_isIndividuallyRational,
      lottery_isFeasible, lottery_revenue⟩,
    fun _ ⟨_, _, hIC, hIR, hF, hr⟩ ↦ hr ▸ revenue_le_of_isTruthful hIC hIR hF⟩

/-! ### Deterministic mechanisms -/

/-- For an incentive compatible, individually rational, feasible mechanism, if good 2 is never
allocated to the buyer with values `(1, 2)` (levels `(0, 1)`), revenue is at most `119/36`; the
other allocation probabilities may be fractional. -/
theorem revenue_le_of_secondGood_eq_zero {alloc : BuyerType → ℝ × ℝ} {pay : BuyerType → ℝ}
    (hIC : IsTruthful alloc pay) (hIR : IsIndividuallyRational alloc pay)
    (hfeas : IsFeasible alloc) (h12 : (alloc (0, 1)).2 = 0) :
    revenue pay ≤ 119 / 36 := by
  have hic := isTruthful_iff.mp hIC
  have hir : ∀ t, 0 ≤ value t (alloc t) - pay t := hIR
  rw [revenue_eq]
  have ir_00 := hir (0, 0)
  have ic_01_00 := hic (0, 1) (0, 0)
  have ic_02_12 := hic (0, 2) (1, 2)
  have ic_02_20 := hic (0, 2) (2, 0)
  have ic_02_21 := hic (0, 2) (2, 1)
  have ic_10_00 := hic (1, 0) (0, 0)
  have ic_10_01 := hic (1, 0) (0, 1)
  have ic_11_00 := hic (1, 1) (0, 0)
  have ic_11_02 := hic (1, 1) (0, 2)
  have ic_11_10 := hic (1, 1) (1, 0)
  have ic_12_02 := hic (1, 2) (0, 2)
  have ic_12_11 := hic (1, 2) (1, 1)
  have ic_12_21 := hic (1, 2) (2, 1)
  have ic_20_10 := hic (2, 0) (1, 0)
  have ic_21_11 := hic (2, 1) (1, 1)
  have ic_21_12 := hic (2, 1) (1, 2)
  have ic_21_20 := hic (2, 1) (2, 0)
  have ic_22_12 := hic (2, 2) (1, 2)
  have cap2_02 := (hfeas (0, 2)).2.2.2
  have cap2_12 := (hfeas (1, 2)).2.2.2
  have cap1_20 := (hfeas (2, 0)).2.1
  have cap1_21 := (hfeas (2, 1)).2.1
  have cap1_22 := (hfeas (2, 2)).2.1
  have cap2_22 := (hfeas (2, 2)).2.2.2
  have nn1_00 := (hfeas (0, 0)).1
  have nn2_00 := (hfeas (0, 0)).2.2.1
  simp only [value, level] at ir_00 ic_01_00 ic_02_12 ic_02_20 ic_02_21 ic_10_00 ic_10_01 ic_11_00
  simp only [value, level] at ic_11_02 ic_11_10 ic_12_02 ic_12_11 ic_12_21 ic_20_10 ic_21_11
  simp only [value, level] at ic_21_12 ic_21_20 ic_22_12
  linear_combination (1 : ℝ) * ir_00 + (1/6 : ℝ) * ic_01_00 + (1/36 : ℝ) * ic_02_12 +
      (1/72 : ℝ) * ic_02_20 + (5/72 : ℝ) * ic_02_21 + (1/6 : ℝ) * ic_10_00 + (1/12 : ℝ) * ic_10_01 +
      (23/36 : ℝ) * ic_11_00 + (1/36 : ℝ) * ic_11_02 + (1/12 : ℝ) * ic_11_10 +
      (1/36 : ℝ) * ic_12_02 + (1/4 : ℝ) * ic_12_11 + (7/72 : ℝ) * ic_12_21 + (1/12 : ℝ) * ic_20_10 +
      (1/4 : ℝ) * ic_21_11 + (5/72 : ℝ) * ic_21_12 + (1/72 : ℝ) * ic_21_20 + (1/9 : ℝ) * ic_22_12 +
      (5/18 : ℝ) * cap2_02 + (29/36 : ℝ) * cap2_12 + (19/72 : ℝ) * cap1_20 + (77/72 : ℝ) * cap1_21 +
      (4/9 : ℝ) * cap1_22 + (4/9 : ℝ) * cap2_22 + (7/9 : ℝ) * nn1_00 + (7/9 : ℝ) * nn2_00 +
      (1/4 : ℝ) * h12

/-- For an incentive compatible, individually rational, feasible mechanism, if good 2 is
allocated to the buyer with values `(1, 2)` (levels `(0, 1)`) with probability `0` or `1`, revenue
is at most `121/36 < 61/18`; the other allocation probabilities may be fractional. -/
theorem revenue_le_of_secondGood_integral {alloc : BuyerType → ℝ × ℝ} {pay : BuyerType → ℝ}
    (hIC : IsTruthful alloc pay) (hIR : IsIndividuallyRational alloc pay)
    (hfeas : IsFeasible alloc) (h12 : (alloc (0, 1)).2 = 0 ∨ (alloc (0, 1)).2 = 1) :
    revenue pay ≤ 121 / 36 := by
  have hic := isTruthful_iff.mp hIC
  have hir : ∀ t, 0 ≤ value t (alloc t) - pay t := hIR
  rw [revenue_eq]
  rcases h12 with h12 | h12
  · have h := revenue_le_of_secondGood_eq_zero hIC hIR hfeas h12
    rw [revenue_eq] at h
    linarith
  · have ir_00 := hir (0, 0)
    have ic_01_00 := hic (0, 1) (0, 0)
    have ic_02_01 := hic (0, 2) (0, 1)
    have ic_10_00 := hic (1, 0) (0, 0)
    have ic_11_01 := hic (1, 1) (0, 1)
    have ic_11_10 := hic (1, 1) (1, 0)
    have ic_11_20 := hic (1, 1) (2, 0)
    have ic_11_21 := hic (1, 1) (2, 1)
    have ic_11_22 := hic (1, 1) (2, 2)
    have ic_12_01 := hic (1, 2) (0, 1)
    have ic_12_02 := hic (1, 2) (0, 2)
    have ic_12_11 := hic (1, 2) (1, 1)
    have ic_20_10 := hic (2, 0) (1, 0)
    have ic_20_11 := hic (2, 0) (1, 1)
    have ic_21_11 := hic (2, 1) (1, 1)
    have ic_21_12 := hic (2, 1) (1, 2)
    have ic_22_21 := hic (2, 2) (2, 1)
    have cap2_02 := (hfeas (0, 2)).2.2.2
    have cap2_12 := (hfeas (1, 2)).2.2.2
    have cap1_20 := (hfeas (2, 0)).2.1
    have cap1_21 := (hfeas (2, 1)).2.1
    have cap1_22 := (hfeas (2, 2)).2.1
    have cap2_22 := (hfeas (2, 2)).2.2.2
    have nn1_00 := (hfeas (0, 0)).1
    have nn2_00 := (hfeas (0, 0)).2.2.1
    have nn1_01 := (hfeas (0, 1)).1
    simp only [value, level] at ir_00 ic_01_00 ic_02_01 ic_10_00 ic_11_01 ic_11_10 ic_11_20 ic_11_21
    simp only [value, level] at ic_11_22 ic_12_01 ic_12_02 ic_12_11 ic_20_10 ic_20_11 ic_21_11
    simp only [value, level] at ic_21_12 ic_22_21
    linear_combination (1 : ℝ) * ir_00 + (13/18 : ℝ) * ic_01_00 + (1/9 : ℝ) * ic_02_01 +
        (1/4 : ℝ) * ic_10_00 + (37/72 : ℝ) * ic_11_01 + (1/12 : ℝ) * ic_11_10 +
        (1/18 : ℝ) * ic_11_20 + (1/18 : ℝ) * ic_11_21 + (1/18 : ℝ) * ic_11_22 +
        (1/72 : ℝ) * ic_12_01 + (1/18 : ℝ) * ic_12_02 + (19/72 : ℝ) * ic_12_11 +
        (1/12 : ℝ) * ic_20_10 + (1/36 : ℝ) * ic_20_11 + (2/9 : ℝ) * ic_21_11 +
        (1/6 : ℝ) * ic_21_12 + (1/6 : ℝ) * ic_22_21 + (2/9 : ℝ) * cap2_02 + (1 : ℝ) * cap2_12 +
        (1/3 : ℝ) * cap1_20 + (7/9 : ℝ) * cap1_21 + (5/9 : ℝ) * cap1_22 + (5/9 : ℝ) * cap2_22 +
        (2/9 : ℝ) * nn1_00 + (25/36 : ℝ) * nn2_00 + (4/9 : ℝ) * nn1_01 - (1/12 : ℝ) * h12

/-- For an incentive compatible, individually rational, feasible mechanism, if good 2 is
allocated to the buyer with values `(1, 2)` (levels `(0, 1)`) and good 1 to the buyer with values
`(2, 1)` (levels `(1, 0)`) with probability `0` or `1`, revenue is at most `10/3`. Only these two
allocation probabilities need to be `0` or `1`; the other sixteen may be fractional. -/
theorem revenue_le_of_secondGood_firstGood_integral
    {alloc : BuyerType → ℝ × ℝ} {pay : BuyerType → ℝ}
    (hIC : IsTruthful alloc pay) (hIR : IsIndividuallyRational alloc pay)
    (hfeas : IsFeasible alloc) (h12 : (alloc (0, 1)).2 = 0 ∨ (alloc (0, 1)).2 = 1)
    (h21 : (alloc (1, 0)).1 = 0 ∨ (alloc (1, 0)).1 = 1) :
    revenue pay ≤ 10 / 3 := by
  have hic := isTruthful_iff.mp hIC
  have hir : ∀ t, 0 ≤ value t (alloc t) - pay t := hIR
  rw [revenue_eq]
  rcases h12 with h12 | h12
  · have h := revenue_le_of_secondGood_eq_zero hIC hIR hfeas h12
    rw [revenue_eq] at h
    linarith
  · rcases h21 with h21 | h21
    · have ir_00 := hir (0, 0)
      have ic_01_00 := hic (0, 1) (0, 0)
      have ic_01_10 := hic (0, 1) (1, 0)
      have ic_02_01 := hic (0, 2) (0, 1)
      have ic_10_00 := hic (1, 0) (0, 0)
      have ic_11_02 := hic (1, 1) (0, 2)
      have ic_11_22 := hic (1, 1) (2, 2)
      have ic_12_01 := hic (1, 2) (0, 1)
      have ic_12_11 := hic (1, 2) (1, 1)
      have ic_20_12 := hic (2, 0) (1, 2)
      have ic_21_11 := hic (2, 1) (1, 1)
      have ic_21_12 := hic (2, 1) (1, 2)
      have ic_21_20 := hic (2, 1) (2, 0)
      have ic_22_12 := hic (2, 2) (1, 2)
      have ic_22_21 := hic (2, 2) (2, 1)
      have cap2_02 := (hfeas (0, 2)).2.2.2
      have cap2_12 := (hfeas (1, 2)).2.2.2
      have cap1_20 := (hfeas (2, 0)).2.1
      have cap1_21 := (hfeas (2, 1)).2.1
      have cap1_22 := (hfeas (2, 2)).2.1
      have cap2_22 := (hfeas (2, 2)).2.2.2
      have nn1_00 := (hfeas (0, 0)).1
      have nn2_00 := (hfeas (0, 0)).2.2.1
      have nn1_02 := (hfeas (0, 2)).1
      simp only [value, level] at ir_00 ic_01_00 ic_01_10 ic_02_01 ic_10_00 ic_11_02 ic_11_22
      simp only [value, level] at ic_12_01 ic_12_11 ic_20_12 ic_21_11 ic_21_12 ic_21_20 ic_22_12
      simp only [value, level] at ic_22_21
      linear_combination (1 : ℝ) * ir_00 + (29/36 : ℝ) * ic_01_00 + (1/12 : ℝ) * ic_01_10 +
          (13/18 : ℝ) * ic_02_01 + (1/6 : ℝ) * ic_10_00 + (2/3 : ℝ) * ic_11_02 +
          (1/12 : ℝ) * ic_11_22 + (1/12 : ℝ) * ic_12_01 + (1/4 : ℝ) * ic_12_11 +
          (1/9 : ℝ) * ic_20_12 + (1/4 : ℝ) * ic_21_11 + (1/36 : ℝ) * ic_21_12 +
          (1/18 : ℝ) * ic_21_20 + (1/36 : ℝ) * ic_22_12 + (1/6 : ℝ) * ic_22_21 +
          (14/9 : ℝ) * cap2_02 + (19/18 : ℝ) * cap2_12 + (2/9 : ℝ) * cap1_20 + (2/3 : ℝ) * cap1_21 +
          (11/18 : ℝ) * cap1_22 + (11/18 : ℝ) * cap2_22 + (5/36 : ℝ) * nn1_00 + (7/9 : ℝ) * nn2_00 -
          (13/9 : ℝ) * h12 + (1/4 : ℝ) * h21 + (11/18 : ℝ) * nn1_02
    · have ir_00 := hir (0, 0)
      have ic_01_00 := hic (0, 1) (0, 0)
      have ic_02_01 := hic (0, 2) (0, 1)
      have ic_10_00 := hic (1, 0) (0, 0)
      have ic_11_01 := hic (1, 1) (0, 1)
      have ic_11_02 := hic (1, 1) (0, 2)
      have ic_11_22 := hic (1, 1) (2, 2)
      have ic_12_01 := hic (1, 2) (0, 1)
      have ic_12_21 := hic (1, 2) (2, 1)
      have ic_20_10 := hic (2, 0) (1, 0)
      have ic_21_10 := hic (2, 1) (1, 0)
      have ic_21_20 := hic (2, 1) (2, 0)
      have ic_22_11 := hic (2, 2) (1, 1)
      have ic_22_12 := hic (2, 2) (1, 2)
      have cap2_02 := (hfeas (0, 2)).2.2.2
      have cap2_12 := (hfeas (1, 2)).2.2.2
      have cap1_20 := (hfeas (2, 0)).2.1
      have cap1_21 := (hfeas (2, 1)).2.1
      have cap1_22 := (hfeas (2, 2)).2.1
      have cap2_22 := (hfeas (2, 2)).2.2.2
      have nn1_00 := (hfeas (0, 0)).1
      have nn2_00 := (hfeas (0, 0)).2.2.1
      have nn1_01 := (hfeas (0, 1)).1
      have nn2_10 := (hfeas (1, 0)).2.2.1
      simp only [value, level] at ir_00 ic_01_00 ic_02_01 ic_10_00 ic_11_01 ic_11_02 ic_11_22
      simp only [value, level] at ic_12_01 ic_12_21 ic_20_10 ic_21_10 ic_21_20 ic_22_11 ic_22_12
      linear_combination (1 : ℝ) * ir_00 + (1/2 : ℝ) * ic_01_00 + (1/9 : ℝ) * ic_02_01 +
          (17/36 : ℝ) * ic_10_00 + (5/36 : ℝ) * ic_11_01 + (1/18 : ℝ) * ic_11_02 +
          (11/36 : ℝ) * ic_11_22 + (1/6 : ℝ) * ic_12_01 + (1/6 : ℝ) * ic_12_21 +
          (1/9 : ℝ) * ic_20_10 + (5/18 : ℝ) * ic_21_10 + (1/18 : ℝ) * ic_21_20 +
          (1/4 : ℝ) * ic_22_11 + (1/6 : ℝ) * ic_22_12 + (1/3 : ℝ) * cap2_02 + (2/3 : ℝ) * cap2_12 +
          (2/9 : ℝ) * cap1_20 + (1 : ℝ) * cap1_21 + (19/18 : ℝ) * cap1_22 + (19/18 : ℝ) * cap2_22 +
          (4/9 : ℝ) * nn1_00 + (17/36 : ℝ) * nn2_00 + (2/9 : ℝ) * nn1_01 - (7/18 : ℝ) * h12 -
          (11/18 : ℝ) * h21 + (7/36 : ℝ) * nn2_10

/-- Every deterministic incentive compatible, individually rational mechanism earns at most
`10/3`. -/
theorem revenue_le_of_isDeterministic {alloc : BuyerType → ℝ × ℝ} {pay : BuyerType → ℝ}
    (hIC : IsTruthful alloc pay) (hIR : IsIndividuallyRational alloc pay)
    (hdet : IsDeterministic alloc) : revenue pay ≤ 10 / 3 :=
  revenue_le_of_secondGood_firstGood_integral hIC hIR hdet.isFeasible (hdet (0, 1)).2
    (hdet (1, 0)).1

/-- **Hart–Reny, Example 4**: every deterministic incentive compatible, individually rational
mechanism earns strictly less than the lottery menu. -/
theorem revenue_lt_of_isDeterministic {alloc : BuyerType → ℝ × ℝ} {pay : BuyerType → ℝ}
    (hIC : IsTruthful alloc pay) (hIR : IsIndividuallyRational alloc pay)
    (hdet : IsDeterministic alloc) : revenue pay < revenue lotteryPay := by
  rw [lottery_revenue]
  linarith [revenue_le_of_isDeterministic hIC hIR hdet]

/-- Whether a good of the given level is sold when each good is posted at price `2`. -/
noncomputable def soldAtTwo (a : Fin 3) : ℝ := if a = 0 then 0 else 1

/-- Selling each good separately at price `2`. -/
noncomputable def separateAlloc (t : BuyerType) : ℝ × ℝ := (soldAtTwo t.1, soldAtTwo t.2)

/-- The payment when each good is posted at price `2`. -/
noncomputable def separatePay (t : BuyerType) : ℝ := 2 * soldAtTwo t.1 + 2 * soldAtTwo t.2

/-- At price `2` per good, buying a good exactly when its level is above the lowest is a best
reply for each good separately. -/
theorem soldAtTwo_incentive (a c : Fin 3) :
    (level a - 2) * soldAtTwo c ≤ (level a - 2) * soldAtTwo a := by
  fin_cases a <;> fin_cases c <;> norm_num [level, soldAtTwo]

theorem separate_isTruthful : IsTruthful separateAlloc separatePay := by
  refine isTruthful_iff.mpr fun t s ↦ ?_
  simp only [value, separateAlloc, separatePay]
  linarith [soldAtTwo_incentive t.1 s.1, soldAtTwo_incentive t.2 s.2]

theorem separate_isIndividuallyRational : IsIndividuallyRational separateAlloc separatePay := by
  intro t
  rcases t with ⟨i, j⟩
  fin_cases i <;> fin_cases j <;> norm_num [value, level, separateAlloc, separatePay, soldAtTwo]

theorem separate_isDeterministic : IsDeterministic separateAlloc := by
  intro t
  simp only [separateAlloc, soldAtTwo]
  constructor <;> split_ifs <;> simp

theorem separate_revenue : revenue separatePay = 10 / 3 := by
  rw [revenue_eq]
  norm_num [separatePay, soldAtTwo]

/-- The optimal revenue over deterministic incentive compatible, individually rational
mechanisms is `10/3`, attained by selling each good separately at price `2`. -/
theorem deterministicRevenue_isGreatest :
    IsGreatest {r | ∃ alloc pay, IsTruthful alloc pay ∧ IsIndividuallyRational alloc pay ∧
      IsDeterministic alloc ∧ revenue pay = r} (10 / 3) :=
  ⟨⟨separateAlloc, separatePay, separate_isTruthful, separate_isIndividuallyRational,
      separate_isDeterministic, separate_revenue⟩,
    fun _ ⟨_, _, hIC, hIR, hdet, hr⟩ ↦ hr ▸ revenue_le_of_isDeterministic hIC hIR hdet⟩

end MathlibExt.GameTheory.MechanismDesign.LotteryRevenueGap
