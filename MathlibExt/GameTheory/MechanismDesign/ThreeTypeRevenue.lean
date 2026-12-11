/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Basic.Real.Basic
public import MathlibExt.GameTheory.MechanismDesign.RevelationPrinciple
import Mathlib.Algebra.Order.Field.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-! # An exact two-item, three-type revenue certificate

The additive values `(2, 0)`, `(0, 2)`, `(3, 3)` have masses `1/4`, `1/4`, `1/2`.
For this constructed exercise, independent posted prices and pure bundling both earn at most `3`.
Writing a menu entry as `(first marginal, second marginal; expected payment)`, the menu with the
outside option and `(1/2, 0; 1/2)`, `(0, 1; 2)`, `(1, 1; 5)` earns `25/8` when utility ties are
broken in the seller's favor, toward the higher expected payment. Its half-item lottery charges `1`
on success and nothing on failure. A deterministic menu attains the unrestricted finite-type DSIC
and IR optimum `7/2`. The upper bound is a finite LP certificate: it uses two
individual-rationality rows, two deviation rows, and marginal capacity bounds.

Menus and menu entries are as in Hart and Nisan, *Selling Multiple Correlated Goods: Revenue
Maximization and Menu-Size Complexity*, J. Econ. Theory 183 (2019), §3.2. The numbers here are an
original exercise, not an example from that paper.
-/

@[expose] public section

namespace MathlibExt.GameTheory.MechanismDesign.ThreeTypeRevenue

/-- The two goods. -/
inductive Item where
  | first | second
  deriving DecidableEq

instance : Fintype Item where
  elems := {.first, .second}
  complete j := by cases j <;> simp

/-- The three types in the first buyer's report space. -/
inductive BuyerType where
  | left | right | high
  deriving DecidableEq

instance : Fintype BuyerType where
  elems := {.left, .right, .high}
  complete t := by cases t <;> simp

/-- Additive singleton values of the first buyer. -/
noncomputable def value : BuyerType → Item → ℝ
  | .left, .first | .right, .second => 2
  | .left, .second | .right, .first => 0
  | .high, _ => 3

/-- The probability mass of a first-buyer type. -/
noncomputable def mass : BuyerType → ℝ
  | .left | .right => 1 / 4
  | .high => 1 / 2

/-- The fixed first-buyer law has nonnegative weights. -/
theorem mass_nonneg (t : BuyerType) : 0 ≤ mass t := by
  cases t <;> norm_num [mass]

/-- Expectation under the fixed first-buyer law. -/
noncomputable def average (f : BuyerType → ℝ) : ℝ := ∑ t, mass t * f t

/-- `average f = (f left + f right + 2 f high) / 4`. -/
theorem average_eq (f : BuyerType → ℝ) :
    average f = (f .left + f .right + 2 * f .high) / 4 := by
  have hall : (Finset.univ : Finset BuyerType) = {.left, .right, .high} := by
    ext t
    cases t <;> simp
  rw [average, hall, Finset.sum_insert, Finset.sum_insert, Finset.sum_singleton]
  · simp only [mass]
    ring
  · decide
  · decide

/-- The first-buyer law is normalized. -/
theorem mass_sum : ∑ t, mass t = 1 := by
  simpa [average] using (show average (fun _ ↦ 1) = 1 by rw [average_eq]; norm_num)

/-- An expected allocation and transfer for this additive buyer. Marginals are real, and
transfers may be signed. The separately stated feasibility constraint is coordinatewise. -/
structure ExpectedOutcome where
  /-- Probability of receiving each good. -/
  alloc : Item → ℝ
  /-- Expected transfer to the seller. -/
  payment : ℝ

/-- Expected utility is the sum of the two singleton values times their delivery probabilities,
minus the expected payment. -/
noncomputable def utility (t : BuyerType) (o : ExpectedOutcome) : ℝ :=
  value t .first * o.alloc .first + value t .second * o.alloc .second - o.payment

/-- Feasibility of a one-buyer marginal allocation rule. -/
def Feasible (rule : BuyerType → ExpectedOutcome) : Prop :=
  ∀ t j, 0 ≤ (rule t).alloc j ∧ (rule t).alloc j ≤ 1

/-- Incentive compatibility in expected utility for the first buyer. -/
def Truthful (rule : BuyerType → ExpectedOutcome) : Prop :=
  ∀ t r, utility t (rule r) ≤ utility t (rule t)

/-- The one-buyer inequalities are the existing direct DSIC predicate on expected outcomes. -/
theorem truthful_iff_dsic (rule : BuyerType → ExpectedOutcome) :
    Truthful rule ↔ IsDominantStrategyIncentiveCompatible (fun (_ : Unit) ↦ utility)
      (fun reports ↦ rule (reports ())) := by
  constructor
  · intro h i reports r
    cases i
    simpa using h (reports ()) r
  · intro h t r
    simpa using h () (fun _ ↦ t) r

/-- Profilewise individual rationality in expected utility. -/
def IndividuallyRational (rule : BuyerType → ExpectedOutcome) : Prop :=
  ∀ t, 0 ≤ utility t (rule t)

/-- The expected seller revenue of a one-buyer rule. -/
noncomputable def revenue (rule : BuyerType → ExpectedOutcome) : ℝ :=
  average (fun t ↦ (rule t).payment)

/-- Menu alternatives, including the outside option. -/
inductive Entry where
  | outside | left | right | bundle
  deriving DecidableEq

/-- The left singleton entry is either a fair lottery or a deterministic delivery. -/
inductive Menu where
  | lottery | deterministic
  deriving DecidableEq

/-- Whether the selected option delivers this item in the specified coin outcome. -/
def gets : Menu → Entry → Bool → Item → Bool
  | _, .outside, _, _ => false
  | .lottery, .left, coin, j => coin && decide (j = .first)
  | .deterministic, .left, _, j => decide (j = .first)
  | _, .right, _, j => decide (j = .second)
  | _, .bundle, _, _ => true

/-- State-contingent charge. The half-item lottery charges `1` only on success. -/
noncomputable def charge : Menu → Entry → Bool → ℝ
  | _, .outside, _ => 0
  | .lottery, .left, coin => if coin then 1 else 0
  | .deterministic, .left, _ | _, .right, _ => 2
  | _, .bundle, _ => 5

/-- The mean of the two outcomes of a fair coin. -/
noncomputable def coinMean (f : Bool → ℝ) : ℝ := (f false + f true) / 2

/-- Real indicator of whether an item is delivered. -/
noncomputable def indicator (b : Bool) : ℝ := if b then 1 else 0

/-- The expected marginals and transfer of a menu option. -/
noncomputable def menuOutcome (m : Menu) (e : Entry) : ExpectedOutcome where
  alloc j := coinMean (fun coin ↦ indicator (gets m e coin j))
  payment := coinMean (charge m e)

/-- Utility in a realized menu outcome, evaluated using the buyer's true type. -/
noncomputable def realizedUtility (t : BuyerType) (m : Menu) (e : Entry) (coin : Bool) : ℝ :=
  value t .first * indicator (gets m e coin .first) +
    value t .second * indicator (gets m e coin .second) - charge m e coin

/-- The additive marginal formula agrees with averaging the actual menu outcomes. -/
theorem utility_menuOutcome (t : BuyerType) (m : Menu) (e : Entry) :
    utility t (menuOutcome m e) = coinMean (realizedUtility t m e) := by
  unfold utility menuOutcome realizedUtility coinMean
  dsimp only
  ring

/-- The chosen menu entry as a function of the report. The same lookup works for both menus. -/
def chosen : BuyerType → Entry
  | .left => .left
  | .right => .right
  | .high => .bundle

/-- Complete utility table, with columns outside, left entry, right singleton and bundle. Under the
lottery menu the rows of the left, right and high types are `(0, 1/2, -2, -3)`,
`(0, -1/2, 0, -3)` and `(0, 1, 1, 1)`; the deterministic menu changes only the left-entry column,
to `0`, `-2`, `1`. -/
theorem utility_table (m : Menu) (t : BuyerType) :
    (utility t (menuOutcome m .outside), utility t (menuOutcome m .left),
      utility t (menuOutcome m .right), utility t (menuOutcome m .bundle)) =
    match t, m with
    | .left, .lottery => (0, 1 / 2, -2, -3)
    | .left, .deterministic => (0, 0, -2, -3)
    | .right, .lottery => (0, -1 / 2, 0, -3)
    | .right, .deterministic => (0, -2, 0, -3)
    | .high, _ => (0, 1, 1, 1) := by
  cases t <;> cases m <;> norm_num [utility, menuOutcome, value, charge, coinMean, indicator, gets]

/-- The lookup implements utility maximization, breaking ties by highest expected payment.
The winner strictly beats every distinct alternative by these two keys, so the fixed residual
order is never used on this support. -/
theorem chosen_beats (m : Menu) (t : BuyerType) (e : Entry) (hne : e ≠ chosen t) :
    utility t (menuOutcome m e) < utility t (menuOutcome m (chosen t)) ∨
      (utility t (menuOutcome m e) = utility t (menuOutcome m (chosen t)) ∧
        (menuOutcome m e).payment < (menuOutcome m (chosen t)).payment) := by
  cases t <;> cases m <;> cases e <;> simp [chosen] at hne
  all_goals norm_num [chosen, utility, menuOutcome, value, charge, coinMean, indicator, gets]

/-- The direct expected outcome induced by the chosen entry. -/
noncomputable def menuRule (m : Menu) (t : BuyerType) : ExpectedOutcome :=
  menuOutcome m (chosen t)

/-- Under either menu, no type gains expected utility by reporting another type. -/
theorem menu_truthful (m : Menu) : Truthful (menuRule m) := by
  intro t r
  by_cases he : chosen r = chosen t
  · simp only [menuRule, he, le_refl]
  · rcases chosen_beats m t (chosen r) he with h | ⟨h, _⟩
    · exact h.le
    · exact h.le

/-- The two fair-coin marginals are feasible. -/
theorem menu_feasible (m : Menu) : Feasible (menuRule m) := by
  intro t j
  cases m <;> cases t <;> cases j <;>
    norm_num [menuRule, chosen, menuOutcome, gets, coinMean, indicator]

/-- The charge-on-success convention also ensures realized IR under truthful choice. -/
theorem menu_realized_ir (m : Menu) (t : BuyerType) (coin : Bool) :
    0 ≤ realizedUtility t m (chosen t) coin := by
  cases m <;> cases t <;> cases coin <;>
    norm_num [realizedUtility, chosen, value, gets, charge, indicator]

/-- In particular, both direct menu rules are individually rational in expectation. -/
theorem menu_ir (m : Menu) : IndividuallyRational (menuRule m) := by
  intro t
  rw [menuRule, utility_menuOutcome]
  exact div_nonneg
    (add_nonneg (menu_realized_ir m t false) (menu_realized_ir m t true)) (by norm_num)

/-- The lottery menu earns `25/8`. Its truthful expected payments, `1/2`, `2` and `5`, come from
`charge` at the entries that `chosen` selects. -/
theorem lottery_revenue : revenue (menuRule .lottery) = 25 / 8 := by
  rw [revenue, average_eq]
  norm_num [menuRule, chosen, menuOutcome, charge, coinMean]

/-- The deterministic menu earns `7/2`, from truthful payments `2`, `2` and `5`. -/
theorem deterministic_revenue : revenue (menuRule .deterministic) = 7 / 2 := by
  rw [revenue, average_eq]
  norm_num [menuRule, chosen, menuOutcome, charge, coinMean]

/-- Every feasible, truthful, individually rational rule for this law has expected revenue at most
`7/2`. Marginals are arbitrary reals in `[0, 1]` and transfers are arbitrary reals. -/
theorem revenue_le (rule : BuyerType → ExpectedOutcome) (hf : Feasible rule)
    (ht : Truthful rule) (hi : IndividuallyRational rule) : revenue rule ≤ 7 / 2 := by
  have hirA := hi .left
  have hirB := hi .right
  have hicA := ht .high .left
  have hicB := ht .high .right
  simp only [utility, value, zero_mul, zero_add, add_zero] at hirA hirB hicA hicB
  rw [revenue, average_eq]
  -- With high-type marginals `(x, y)` and low-type marginals `(a, b)` and `(c, d)`, the two
  -- high-to-low IC rows and twice each low-type IR row give
  -- `4R ≤ 6 (x + y) + a + d - 3b - 3c`. Then `x, y ≤ 1` give the constant `12`, and
  -- `a, d ≤ 1` and `b, c ≥ 0` give `4R ≤ 14`.
  have hmid : (rule .left).payment + (rule .right).payment + 2 * (rule .high).payment ≤
      12 + (rule .left).alloc .first + (rule .right).alloc .second -
        3 * (rule .left).alloc .second - 3 * (rule .right).alloc .first := by
    linear_combination 2 * hirA + 2 * hirB + hicA + hicB +
      6 * (hf .high .first).2 + 6 * (hf .high .second).2
  linarith only [hmid, (hf .left .first).2, (hf .right .second).2,
    (hf .left .second).1, (hf .right .first).1]

/-- The greatest revenue among feasible, truthful and individually rational rules for this law is
`7/2`, attained by the deterministic menu. -/
theorem optimal_revenue : IsGreatest
    {r : ℝ | ∃ rule : BuyerType → ExpectedOutcome,
      Feasible rule ∧ Truthful rule ∧ IndividuallyRational rule ∧ revenue rule = r} (7 / 2) := by
  refine ⟨⟨menuRule .deterministic, menu_feasible _, menu_truthful _, menu_ir _,
    deterministic_revenue⟩, ?_⟩
  rintro r ⟨rule, hf, ht, hi, rfl⟩
  exact revenue_le rule hf ht hi

/-- On either singleton marginal, no real posted price earns more than `3/2`. The buyer buys at
equality. -/
theorem item_posted_le (j : Item) (p : ℝ) :
    average (fun t ↦ if p ≤ value t j then p else 0) ≤ 3 / 2 := by
  rw [average_eq]
  by_cases h0 : p ≤ 0 <;> by_cases h2 : p ≤ 2 <;> by_cases h3 : p ≤ 3 <;>
    cases j <;> simp only [value, h0, h2, h3, ↓reduceIte] <;> linarith

/-- The revenue from two independent item prices, with no restriction on which items are bought.
Each item is bought exactly when its price is at most its value. -/
noncomputable def separateRevenue (p q : ℝ) : ℝ :=
  average (fun t ↦ if p ≤ value t .first then p else 0) +
    average (fun t ↦ if q ≤ value t .second then q else 0)

/-- Pricing both items at `3` earns `3`. -/
theorem separateRevenue_three : separateRevenue 3 3 = 3 := by
  rw [separateRevenue, average_eq, average_eq]
  norm_num [value]

/-- One-buyer separate-sale revenue has attained supremum `3`. -/
theorem separate_optimum : IsGreatest
    {r : ℝ | ∃ p q : ℝ, 0 ≤ p ∧ 0 ≤ q ∧ separateRevenue p q = r} 3 := by
  refine ⟨⟨3, 3, by norm_num, by norm_num, separateRevenue_three⟩, ?_⟩
  rintro r ⟨p, q, -, -, rfl⟩
  unfold separateRevenue
  linarith [item_posted_le .first p, item_posted_le .second q]

/-- The one-buyer pure grand bundle benchmark at a single price, bought at equality. -/
noncomputable def bundleRevenue (p : ℝ) : ℝ :=
  average (fun t ↦ if p ≤ value t .first + value t .second then p else 0)

/-- Pricing the grand bundle at `6` earns `3`. -/
theorem bundleRevenue_six : bundleRevenue 6 = 3 := by
  rw [bundleRevenue, average_eq]
  norm_num [value]

/-- One-buyer pure-bundle revenue has attained supremum `3`. -/
theorem bundle_optimum : IsGreatest {r : ℝ | ∃ p : ℝ, 0 ≤ p ∧ bundleRevenue p = r} 3 := by
  refine ⟨⟨6, by norm_num, bundleRevenue_six⟩, ?_⟩
  rintro r ⟨p, -, rfl⟩
  rw [bundleRevenue, average_eq]
  by_cases h2 : p ≤ 2 <;> by_cases h6 : p ≤ 6 <;> norm_num [value, h2, h6] <;> linarith

end MathlibExt.GameTheory.MechanismDesign.ThreeTypeRevenue
