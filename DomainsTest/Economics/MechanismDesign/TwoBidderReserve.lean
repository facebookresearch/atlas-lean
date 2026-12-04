/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import Domains.Economics.MechanismDesign.TwoBidderReserve
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

/-!
# Tests and exercises: second-price auction versus reserve price `3`

Checks of the definitions at single profiles, the welfare and revenue comparison, and
falsification controls: a mechanism that is individually rational but not incentive compatible,
a winner rule to which the VCG theorem does not apply, and reserve prices other than `3`.
-/

namespace Domains.Economics.MechanismDesign.TwoBidderReserve.Test

open Domains.Economics.MechanismDesign.TwoBidderReserve
open MathlibExt.GameTheory.MechanismDesign
open Value

/-! ### Warm-up: the profile table -/

/-- High against low: both mechanisms sell to buyer `0`; the ordinary price is `1`, the reserve
price is `3`. -/
example :
    secondPriceWinner ![high, low] = 0 ∧ secondPricePayment ![high, low] 0 = 1 ∧
      reserveWinner 3 ![high, low] = some 0 ∧ reservePayment 3 ![high, low] 0 = 3 := by
  norm_num [secondPriceWinner, secondPricePayment, reserveWinner, reservePayment]

/-- Low against high: buyer `1` wins both auctions. -/
example :
    secondPriceWinner ![low, high] = 1 ∧ secondPricePayment ![low, high] 1 = 1 ∧
      reserveWinner 3 ![low, high] = some 1 ∧ reservePayment 3 ![low, high] 1 = 3 := by
  norm_num [secondPriceWinner, secondPricePayment, reserveWinner, reservePayment]

/-- A tie at `3`: the fixed priority gives the item to buyer `0`, who pays `3` in both. -/
example :
    secondPriceWinner ![high, high] = 0 ∧ secondPricePayment ![high, high] 0 = 3 ∧
      reserveWinner 3 ![high, high] = some 0 ∧ reservePayment 3 ![high, high] 0 = 3 := by
  norm_num [secondPriceWinner, secondPricePayment, reserveWinner, reservePayment]

/-- Two low types: the ordinary auction sells at `1`; the reserve price keeps the item. -/
example :
    secondPriceWinner ![low, low] = 0 ∧ secondPricePayment ![low, low] 0 = 1 ∧
      reserveWinner 3 ![low, low] = none ∧ reserveRevenue 3 ![low, low] = 0 := by
  norm_num [secondPriceWinner, secondPricePayment, reserveWinner, reserveRevenue,
    reservePayment]

/-- The loser pays nothing. -/
example : secondPricePayment ![high, low] 1 = 0 ∧ reservePayment 3 ![high, low] 1 = 0 := by
  norm_num [secondPriceWinner, secondPricePayment, reserveWinner, reservePayment]

/-- The prior is the independent product and is normalized. -/
example (θ : Fin 2 → Value) : prior θ = typeProb (θ 0) * typeProb (θ 1) := by
  simp [prior, Fin.prod_univ_two]

example : expect (fun _ => 1) = 1 := expect_one

/-- The main statements, with their exact values. -/
example : expect secondPriceRevenue = 3 / 2 := expectedRevenue_secondPrice
example : expect (reserveRevenue 3) = 9 / 4 := expectedRevenue_reserve_three
example : expect secondPriceWelfare = 5 / 2 := expectedWelfare_secondPrice
example : expect (reserveWelfare 3) = 9 / 4 := expectedWelfare_reserve_three
example : IsDSICOn saleValue secondPriceWinner secondPricePayment := secondPrice_isDSICOn
example : IsExPostIROn saleValue secondPriceWinner secondPricePayment := secondPrice_isExPostIROn
example : IsDSICOn reserveValue (reserveWinner 3) (reservePayment 3) := reserve_isDSICOn 3
example : IsExPostIROn reserveValue (reserveWinner 3) (reservePayment 3) :=
  reserve_isExPostIROn 3

/-- The bridge keeps every report: a high buyer `0` facing a low rival cannot gain by reporting
low in the ordinary auction; its value stays the true value `3`. -/
example :
    saleValue 0 high (secondPriceWinner (Function.update ![high, low] 0 low)) -
        secondPricePayment (Function.update ![high, low] 0 low) 0 ≤
      payoff saleValue secondPriceWinner secondPricePayment ![high, low] 0 :=
  secondPrice_isDSICOn 0 ![high, low] low

/-- The same deviation computed: both reports win at price `1`, so the gain is exactly `0`. -/
example :
    saleValue 0 high (secondPriceWinner (Function.update ![high, low] 0 low)) -
        secondPricePayment (Function.update ![high, low] 0 low) 0 = 2 ∧
      payoff saleValue secondPriceWinner secondPricePayment ![high, low] 0 = 2 := by
  norm_num [saleValue, secondPriceWinner, secondPricePayment, payoff, Function.update_apply]

/-! ### Derivation: revenue and welfare rank the two mechanisms differently -/

/-- **A profile where revenue and welfare pull apart.** At two low types the reserve price `3`
withholds the item, losing welfare `1` that the ordinary auction realizes. -/
example : reserveWelfare 3 ![low, low] = 0 ∧ secondPriceWelfare ![low, low] = 1 := by
  norm_num [reserveWelfare, reserveWinner, secondPriceWelfare, secondPriceWinner]

/-- **A profile where the reserve gains revenue at no welfare cost.** -/
example :
    reserveWelfare 3 ![high, low] = secondPriceWelfare ![high, low] ∧
      secondPriceRevenue ![high, low] < reserveRevenue 3 ![high, low] := by
  norm_num [reserveWelfare, reserveWinner, secondPriceWelfare, secondPriceWinner,
    secondPriceRevenue, secondPricePayment, reserveRevenue, reservePayment]

/-- **In expectation the rankings are reversed**: higher revenue for the reserve, higher welfare
for the ordinary auction. -/
example :
    expect secondPriceRevenue < expect (reserveRevenue 3) ∧
      expect (reserveWelfare 3) < expect secondPriceWelfare :=
  ⟨revenue_secondPrice_lt_reserve, welfare_reserve_lt_secondPrice⟩

/-- **Welfare equals revenue plus buyer surplus** in the ordinary auction: `5 / 2 = 3 / 2 + 1`. -/
example :
    expect secondPriceWelfare =
      expect secondPriceRevenue +
        expect (fun θ => ∑ i, payoff saleValue secondPriceWinner secondPricePayment θ i) := by
  rw [expectedWelfare_secondPrice, expectedRevenue_secondPrice, expectedSurplus_secondPrice]
  norm_num

/-! ### Falsification controls -/

/-- **First-price auction.** The higher bidder wins, buyer `0` first in a tie, and pays its own
bid. -/
noncomputable def firstPricePayment (θ : Fin 2 → Value) (i : Fin 2) : ℝ :=
  if secondPriceWinner θ = i then (θ i).toReal else 0

/-- **Individual rationality does not give incentive compatibility.** The first-price auction is
ex-post individually rational (truthful payoffs are `0`) but not DSIC: a high buyer `0` facing a
low rival bids low, still wins by priority, and pays `1` instead of `3`. -/
example :
    IsExPostIROn saleValue secondPriceWinner firstPricePayment ∧
      ¬ IsDSICOn saleValue secondPriceWinner firstPricePayment := by
  refine ⟨fun θ i => ?_, fun h => ?_⟩
  · rw [profile_eq θ]
    fin_cases i <;> cases θ 0 <;> cases θ 1 <;>
      norm_num [saleValue, secondPriceWinner, firstPricePayment]
  · have := h 0 ![high, low] low
    norm_num [saleValue, secondPriceWinner, firstPricePayment, Function.update_apply] at this

/-- **The reserve rule is not welfare-maximizing**, so its incentive compatibility cannot be read
off the VCG theorem through `isDSICOn_groves` with this winner rule: at two low types, selling to
buyer `0` has welfare `1` and keeping the item has welfare `0`. -/
example :
    ¬ ∀ (θ : Fin 2 → Value) (a : Option (Fin 2)),
        VCG.welfare (toValuation reserveValue θ) a ≤
          VCG.welfare (toValuation reserveValue θ) (reserveWinner 3 θ) := by
  intro h
  have := h ![low, low] (some 0)
  norm_num [VCG.welfare, toValuation, reserveValue, reserveWinner, Fin.sum_univ_two] at this

/-! ### Extensions: other reserve prices -/

/-- **Reserve price `0` is the ordinary auction** on this domain, profile by profile. -/
example (θ : Fin 2 → Value) (i : Fin 2) :
    reserveWinner 0 θ = some (secondPriceWinner θ) ∧
      reservePayment 0 θ i = secondPricePayment θ i := by
  rw [profile_eq θ]
  fin_cases i <;> cases θ 0 <;> cases θ 1 <;>
    norm_num [reserveWinner, secondPriceWinner, reservePayment, secondPricePayment]

/-- **Reserve price `2` earns `7 / 4`**, strictly between the ordinary auction and reserve `3`:
beating one benchmark does not identify a revenue optimum. -/
example :
    expect (reserveRevenue 2) = 7 / 4 ∧
      expect secondPriceRevenue < expect (reserveRevenue 2) ∧
      expect (reserveRevenue 2) < expect (reserveRevenue 3) := by
  have h : expect (reserveRevenue 2) = 7 / 4 := by
    rw [expect_eq]
    norm_num [reserveRevenue, reservePayment, reserveWinner]
  rw [h, expectedRevenue_secondPrice, expectedRevenue_reserve_three]
  norm_num

/-- **A reserve above every value sells nothing**, yet stays DSIC and IR. -/
example :
    expect (reserveRevenue 4) = 0 ∧
      IsDSICOn reserveValue (reserveWinner 4) (reservePayment 4) ∧
      IsExPostIROn reserveValue (reserveWinner 4) (reservePayment 4) := by
  refine ⟨?_, reserve_isDSICOn 4, reserve_isExPostIROn 4⟩
  rw [expect_eq]
  norm_num [reserveRevenue, reservePayment, reserveWinner]

end Domains.Economics.MechanismDesign.TwoBidderReserve.Test
