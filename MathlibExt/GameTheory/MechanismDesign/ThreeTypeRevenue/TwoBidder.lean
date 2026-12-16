/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.GameTheory.MechanismDesign.ThreeTypeRevenue
import Mathlib.Data.Fintype.Prod
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-! # Selling the leftovers to a second buyer

The first buyer faces the lottery menu. A fair coin realizes its allocation and charge; only the
left type's half-item lottery depends on it. Only the remaining goods are offered to the second
buyer, at `1/64` each. Both of the second buyer's values are independent fair `0`/`1/32` draws,
also independent of the first buyer and the mechanism coin.
-/

@[expose] public section

namespace MathlibExt.GameTheory.MechanismDesign.ThreeTypeRevenue

/-- The two possible owners of an item. -/
inductive Bidder where
  | first | second
  deriving DecidableEq

/-- The two bits independently indicate whether each singleton value is high. -/
abbrev SecondType := Bool × Bool

/-- The high-value indicator in the corresponding coordinate. -/
def highBit (t : SecondType) : Item → Bool
  | .first => t.1
  | .second => t.2

/-- Singleton value of the second buyer: `1/32` if the item's bit is high, `0` otherwise. -/
noncomputable def secondValue (t : SecondType) (j : Item) : ℝ := indicator (highBit t j) / 32

/-- Product mass of the second buyer's two fair bits. -/
noncomputable def secondMass (_ : SecondType) : ℝ := 1 / 2 * (1 / 2)

/-- Expectation over the second buyer. -/
noncomputable def secondAverage (f : SecondType → ℝ) : ℝ := ∑ s, secondMass s * f s

/-- Expectation under the two independent fair bits, expanded into the four outcomes. -/
theorem secondAverage_eq (f : SecondType → ℝ) :
    secondAverage f =
      (f (false, false) + f (false, true) + f (true, false) + f (true, true)) / 4 := by
  have hall : (Finset.univ : Finset SecondType) =
      {(false, false), (false, true), (true, false), (true, true)} := by
    ext t
    rcases t with ⟨a, b⟩
    cases a <;> cases b <;> simp
  rw [secondAverage, hall, Finset.sum_insert, Finset.sum_insert, Finset.sum_insert,
    Finset.sum_singleton]
  · simp only [secondMass]
    ring
  · decide
  · decide
  · decide

/-- Joint mass is a product across the buyers, not across the first buyer's two goods. -/
noncomputable def jointMass (t : BuyerType) (s : SecondType) : ℝ := mass t * secondMass s

/-- The joint law has no negative mass. -/
theorem jointMass_nonneg (t : BuyerType) (s : SecondType) : 0 ≤ jointMass t s :=
  mul_nonneg (mass_nonneg t) (by norm_num [secondMass])

/-- Expectation over the independent buyer profiles. -/
noncomputable def jointAverage (f : BuyerType → SecondType → ℝ) : ℝ :=
  average (fun t ↦ secondAverage (f t))

/-- Iterated expectation is the expectation with the joint weights. -/
theorem jointAverage_eq_sum (f : BuyerType → SecondType → ℝ) :
    jointAverage f = ∑ t, ∑ s, jointMass t s * f t s := by
  simp only [jointAverage, average, secondAverage, jointMass, Finset.mul_sum, mul_assoc]

/-- The order of conditioning can be reversed because the law is a product. -/
theorem jointAverage_flip (f : BuyerType → SecondType → ℝ) :
    jointAverage f = secondAverage (fun s ↦ average (fun t ↦ f t s)) := by
  simp only [jointAverage, secondAverage_eq, average_eq]
  ring

/-- The joint buyer law is normalized. -/
theorem jointMass_sum : (∑ t, ∑ s, jointMass t s) = 1 := by
  have h : jointAverage (fun _ _ ↦ 1) = 1 := by
    norm_num [jointAverage, average_eq, secondAverage_eq]
  simpa [jointAverage_eq_sum] using h

/-- Bidder types, in the format of the direct DSIC predicate. -/
abbrev Reports : Bidder → Type
  | .first => BuyerType
  | .second => SecondType

/-- An item is available to bidder two exactly when bidder one did not receive it. -/
def leftover (t : BuyerType) (coin : Bool) (j : Item) : Bool :=
  !(gets .lottery (chosen t) coin j)

/-- The posted price `1/64` of each leftover item. -/
noncomputable def leftoverPrice : ℝ := 1 / 64

/-- Acceptance of a leftover offer, by availability and the bidder's reported bit. -/
def accepts (available : Item → Bool) (r : SecondType) (j : Item) : Bool :=
  available j && highBit r j

/-- The price is levied exactly on the accepted offers. -/
noncomputable def leftoverPayment (available : Item → Bool) (r : SecondType) : ℝ :=
  leftoverPrice * (indicator (accepts available r .first) + indicator (accepts available r .second))

/-- A realized allocation with optional owners and a transfer for each bidder. -/
abbrev PhysicalOutcome := (Item → Option Bidder) × (Bidder → ℝ)

/-- Resolve the first menu before making the second offer. Ownership is assigned once per item. -/
noncomputable def physical (t : BuyerType) (r : SecondType) (coin : Bool) : PhysicalOutcome :=
  (fun j ↦ if gets .lottery (chosen t) coin j then some .first
    else if accepts (leftover t coin) r j then some .second else none,
    fun i ↦ match i with
      | .first => charge .lottery (chosen t) coin
      | .second => leftoverPayment (leftover t coin) r)

/-- The first bidder receives exactly what its realized menu option delivers. -/
theorem physical_first_receives (t : BuyerType) (r : SecondType) (coin : Bool) (j : Item) :
    ((physical t r coin).1 j = some .first) ↔ gets .lottery (chosen t) coin j = true := by
  cases hg : gets .lottery (chosen t) coin j <;> cases ha : accepts (leftover t coin) r j <;>
    simp [physical, hg, ha]

/-- The second bidder receives exactly the accepted leftovers, never a reserved item. -/
theorem physical_second_receives (t : BuyerType) (r : SecondType) (coin : Bool) (j : Item) :
    ((physical t r coin).1 j = some .second) ↔ accepts (leftover t coin) r j = true := by
  cases hg : gets .lottery (chosen t) coin j
  · simp [physical, hg]
  · simp [physical, hg, accepts, leftover]

/-- Per realized outcome, no item can be delivered to both bidders. -/
theorem physical_no_double (t : BuyerType) (r : SecondType) (coin : Bool) (j : Item) :
    ¬ ((physical t r coin).1 j = some .first ∧ (physical t r coin).1 j = some .second) := by
  rintro ⟨h₁, h₂⟩
  rw [h₁] at h₂
  cases h₂

/-- The second bidder pays exactly `1/64` per item it actually receives. -/
theorem physical_second_pays (t : BuyerType) (r : SecondType) (coin : Bool) :
    (physical t r coin).2 .second = leftoverPrice *
      (indicator (decide ((physical t r coin).1 .first = some .second)) +
        indicator (decide ((physical t r coin).1 .second = some .second))) := by
  change leftoverPayment (leftover t coin) r = _
  simp [leftoverPayment, physical_second_receives]

/-- Value-minus-price surplus at the posted leftover offers. The value uses the true type `t`,
whereas acceptance uses the report `r`. -/
noncomputable def offerUtility (available : Item → Bool) (t r : SecondType) : ℝ :=
  (secondValue t .first - leftoverPrice) * indicator (accepts available r .first) +
    (secondValue t .second - leftoverPrice) * indicator (accepts available r .second)

private theorem offer_item_truthful (available : Bool) (t r : Bool) :
    (indicator t / 32 - leftoverPrice) * indicator (available && r) ≤
      (indicator t / 32 - leftoverPrice) * indicator (available && t) := by
  cases available <;> cases t <;> cases r <;> norm_num [indicator, leftoverPrice]

/-- Truthful acceptance maximizes surplus separately at every leftover set, including empty. -/
theorem offer_truthful (available : Item → Bool) (t r : SecondType) :
    offerUtility available t r ≤ offerUtility available t t :=
  add_le_add (offer_item_truthful (available .first) t.1 r.1)
    (offer_item_truthful (available .second) t.2 r.2)

/-- Additive valuation less the realized transfer. -/
noncomputable def physicalUtility (i : Bidder) (t : Reports i) (o : PhysicalOutcome) : ℝ :=
  let v : Item → ℝ := match i with
    | .first => value t
    | .second => secondValue t
  v .first * indicator (decide (o.1 .first = some i)) +
    v .second * indicator (decide (o.1 .second = some i)) - o.2 i

private theorem physicalUtility_first (t r : BuyerType) (s : SecondType) (coin : Bool) :
    physicalUtility .first t (physical r s coin) = realizedUtility t .lottery (chosen r) coin := by
  simp [physicalUtility, physical_first_receives, realizedUtility, show
    (physical r s coin).2 .first = charge .lottery (chosen r) coin from rfl]

private theorem physicalUtility_second (t r : SecondType) (s : BuyerType) (coin : Bool) :
    physicalUtility .second t (physical s r coin) = offerUtility (leftover s coin) t r := by
  simp only [physicalUtility, physical_second_receives, Bool.decide_eq_true, offerUtility, show
    (physical s r coin).2 .second = leftoverPayment (leftover s coin) r from rfl, leftoverPayment]
  ring

/-- The physical direct rule holds the buyer reports fixed and uses one independent fair coin. -/
noncomputable def physicalRule (reports : ∀ i, Reports i) (coin : Bool) : PhysicalOutcome :=
  physical (reports .first) (reports .second) coin

/-- Realized utility averaged only over the mechanism's independent fair coin. -/
noncomputable def expectedUtility (i : Bidder) (t : Reports i) (out : Bool → PhysicalOutcome) : ℝ :=
  coinMean (fun coin ↦ physicalUtility i t (out coin))

/-- First-buyer expected utility agrees with the one-buyer menu at every pair of reports. -/
theorem expected_first (t r : BuyerType) (s : SecondType) :
    expectedUtility .first t (physical r s) = utility t (menuRule .lottery r) := by
  simp only [expectedUtility, physicalUtility_first, menuRule, utility_menuOutcome]

/-- Second-buyer realized utility is maximized by truth at every possible first report and coin. -/
theorem physical_second_truthful (t r : SecondType) (s : BuyerType) (coin : Bool) :
    physicalUtility .second t (physical s r coin) ≤
      physicalUtility .second t (physical s t coin) := by
  simp only [physicalUtility_second]
  exact offer_truthful (leftover s coin) t r

/-- Dominant-strategy truthfulness in expectation for both buyers, with every rival report fixed.
This does not assert that the first bidder's choice is optimal at each coin result. -/
theorem physical_dsic : IsDominantStrategyIncentiveCompatible expectedUtility physicalRule := by
  intro i θ r
  cases i
  · change expectedUtility .first (θ .first)
        (physical (Function.update θ .first r .first) (Function.update θ .first r .second)) ≤
      expectedUtility .first (θ .first) (physical (θ .first) (θ .second))
    simp only [Function.update_self, Function.update_of_ne (by decide :
      Bidder.second ≠ Bidder.first)]
    rw [expected_first, expected_first]
    exact menu_truthful .lottery (θ .first) r
  · change expectedUtility .second (θ .second)
        (physical (Function.update θ .second r .first) (Function.update θ .second r .second)) ≤
      expectedUtility .second (θ .second) (physical (θ .first) (θ .second))
    simp only [Function.update_self, Function.update_of_ne (by decide :
      Bidder.first ≠ Bidder.second)]
    exact div_le_div_of_nonneg_right (add_le_add
      (physical_second_truthful (θ .second) r (θ .first) false)
      (physical_second_truthful (θ .second) r (θ .first) true)) (by norm_num)

/-- Both truthful bidders have nonnegative utility in each realized outcome. -/
theorem physical_realized_ir (t : BuyerType) (s : SecondType) (coin : Bool) (i : Bidder) :
    (0 : ℝ) ≤ physicalUtility i (match i with | .first => t | .second => s)
      (physical t s coin) := by
  cases i
  · rw [physicalUtility_first]
    exact menu_realized_ir .lottery t coin
  · rw [physicalUtility_second]
    have h := offer_truthful (leftover t coin) s (false, false)
    simpa [offerUtility, accepts, highBit, indicator] using h

/-- Number of items left after the first menu, before the second sale. -/
noncomputable def leftoverCount (t : BuyerType) (coin : Bool) : ℝ :=
  indicator (leftover t coin .first) + indicator (leftover t coin .second)

/-- The first stage leaves `5/8` items in expectation: `3/2` on average after the left type's
lottery, one after the right type's singleton, and none after the bundle. -/
theorem mean_leftoverCount : average (fun t ↦ coinMean (leftoverCount t)) = 5 / 8 := by
  rw [average_eq]
  norm_num [coinMean, leftoverCount, leftover, gets, chosen, indicator]

/-- For a fixed first report and coin, the second buyer's expected payment is the number of
leftover items divided by `128`. -/
theorem mean_leftoverPayment (t : BuyerType) (coin : Bool) :
    secondAverage (fun s ↦ (physical t s coin).2 .second) = leftoverCount t coin / 128 := by
  -- Each leftover item is accepted exactly when its own fair bit is high, with probability
  -- `1/2`, and then costs `1/64`.
  rw [secondAverage_eq]
  cases h₁ : leftover t coin .first <;> cases h₂ : leftover t coin .second <;>
    norm_num [physical, leftoverPayment, leftoverCount, leftoverPrice, accepts, highBit,
      indicator, h₁, h₂]

/-- Averaging an independent fair mechanism coin commutes with the second buyer's law. -/
private theorem secondAverage_coinMean (f : SecondType → Bool → ℝ) :
    secondAverage (fun s ↦ coinMean (f s)) = coinMean (fun c ↦ secondAverage (fun s ↦ f s c)) := by
  simp only [secondAverage_eq, coinMean]
  ring

/-- The second buyer contributes `5/1024` to expected revenue. -/
theorem physical_second_revenue :
    jointAverage (fun t s ↦ coinMean (fun coin ↦ (physical t s coin).2 .second)) = 5 / 1024 := by
  simp only [jointAverage, secondAverage_coinMean, mean_leftoverPayment]
  have h := mean_leftoverCount
  simp only [average_eq, coinMean] at h ⊢
  linarith only [h]

/-- The first buyer still contributes `25/8` to expected revenue. -/
theorem physical_first_revenue :
    jointAverage (fun t s ↦ coinMean (fun coin ↦ (physical t s coin).2 .first)) = 25 / 8 := by
  have h (t : BuyerType) (s : SecondType) (c : Bool) :
      (physical t s c).2 .first = charge .lottery (chosen t) c := rfl
  rw [← lottery_revenue]
  simp only [jointAverage, h, secondAverage_eq, revenue, average_eq, menuRule, menuOutcome]
  ring

/-- Expected seller revenue: the sum of the two realized payments, averaged over both buyers'
types and the mechanism coin. -/
noncomputable def physicalRevenue : ℝ :=
  jointAverage (fun t s ↦ coinMean (fun c ↦ (physical t s c).2 .first + (physical t s c).2 .second))

/-- The physical two-buyer mechanism earns `3205/1024`. -/
theorem physical_revenue : physicalRevenue = 3205 / 1024 := by
  have h₁ := physical_first_revenue
  have h₂ := physical_second_revenue
  simp only [jointAverage, average_eq, secondAverage_eq, coinMean] at h₁ h₂
  simp only [physicalRevenue, jointAverage, average_eq, secondAverage_eq, coinMean]
  linarith only [h₁, h₂]

end MathlibExt.GameTheory.MechanismDesign.ThreeTypeRevenue
