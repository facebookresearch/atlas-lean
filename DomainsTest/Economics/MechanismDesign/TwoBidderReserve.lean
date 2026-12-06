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

namespace DomainsTest.Economics.MechanismDesign.TwoBidderReserve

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
example :
    IsDominantStrategyIncentiveCompatible (Taxation.quasilinearUtility saleValue) secondPrice :=
  secondPrice_isDominantStrategyIncentiveCompatible
example : IsExPostIndividuallyRational (Taxation.quasilinearUtility saleValue) secondPrice :=
  secondPrice_isExPostIndividuallyRational
example :
    IsDominantStrategyIncentiveCompatible (Taxation.quasilinearUtility reserveValue) (reserve 3) :=
  reserve_isDominantStrategyIncentiveCompatible 3
example : IsExPostIndividuallyRational (Taxation.quasilinearUtility reserveValue) (reserve 3) :=
  reserve_isExPostIndividuallyRational 3

/-- DSIC is also Bayesian incentive compatibility for the independent prior, through the existing
private-values lemma. -/
example :
    IsBayesIncentiveCompatible prior (fun θ => by rw [prior_eq]; norm_num)
      (by have h := expect_one; simpa [expect] using h)
      (fun i θ => Taxation.quasilinearUtility reserveValue i (θ i)) (reserve 3) :=
  isBayesIncentiveCompatible_of_isDominantStrategyIncentiveCompatible
    (reserve_isDominantStrategyIncentiveCompatible 3) _ _

/-- The ordinary auction is literally the VCG mechanism with Clarke pivot payments. -/
example :
    VCG.direct (VCG.welfareChoice 0 1)
        (VCG.grovesPayment (VCG.welfareChoice 0 1) VCG.clarkePivot) saleValue =
      secondPrice := secondPrice_eq_vcg

/-- Every report is a deviation: a high buyer `0` facing a low rival cannot gain by reporting
low in the ordinary auction; its value stays the true value `3`. -/
example :
    Taxation.quasilinearUtility saleValue 0 high
        (secondPrice (Function.update ![high, low] 0 low)) ≤
      Taxation.quasilinearUtility saleValue 0 high (secondPrice ![high, low]) :=
  secondPrice_isDominantStrategyIncentiveCompatible 0 ![high, low] low

/-- The same deviation computed: both reports win at price `1`, so the gain is exactly `0`. -/
example :
    Taxation.quasilinearUtility saleValue 0 high
        (secondPrice (Function.update ![high, low] 0 low)) = 2 ∧
      Taxation.quasilinearUtility saleValue 0 high (secondPrice ![high, low]) = 2 := by
  norm_num [Taxation.quasilinearUtility, secondPrice, saleValue, secondPriceWinner,
    secondPricePayment, Function.update_apply]

/-! ### Derivation: revenue and welfare rank the two mechanisms differently -/

/-- **At two low types the reserve loses on both measures.** The reserve price `3` withholds the
item, so its welfare and its revenue are both `0`, while the ordinary auction sells at `1` with
welfare `1` and revenue `1`. Its expected revenue gain comes from the mixed profiles below. -/
example :
    reserveWelfare 3 ![low, low] = 0 ∧ secondPriceWelfare ![low, low] = 1 ∧
      reserveRevenue 3 ![low, low] = 0 ∧ secondPriceRevenue ![low, low] = 1 := by
  norm_num [reserveWelfare, reserveWinner, secondPriceWelfare, secondPriceWinner,
    reserveRevenue, reservePayment, secondPriceRevenue, secondPricePayment]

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
        expect (fun θ => ∑ i, Taxation.quasilinearUtility saleValue i (θ i) (secondPrice θ)) := by
  rw [expectedWelfare_secondPrice, expectedRevenue_secondPrice, expectedSurplus_secondPrice]
  norm_num

/-! ### Falsification controls -/

/-- **First-price auction.** The higher bidder wins, buyer `0` first in a tie, and pays its own
bid. -/
noncomputable def firstPricePayment (θ : Fin 2 → Value) (i : Fin 2) : ℝ :=
  if secondPriceWinner θ = i then (θ i).toReal else 0

/-- **First-price auction** as a direct mechanism. -/
noncomputable def firstPrice (θ : Fin 2 → Value) : Fin 2 × (Fin 2 → ℝ) :=
  (secondPriceWinner θ, firstPricePayment θ)

/-- **Individual rationality does not give incentive compatibility.** The first-price auction is
ex-post individually rational (truthful payoffs are `0`) but not DSIC: a high buyer `0` facing a
low rival bids low, still wins by priority, and pays `1` instead of `3`. -/
example :
    IsExPostIndividuallyRational (Taxation.quasilinearUtility saleValue) firstPrice ∧
      ¬ IsDominantStrategyIncentiveCompatible (Taxation.quasilinearUtility saleValue)
        firstPrice := by
  refine ⟨fun i θ => ?_, fun h => ?_⟩
  · rw [profile_eq θ]
    fin_cases i <;> cases θ 0 <;> cases θ 1 <;>
      norm_num [Taxation.quasilinearUtility, firstPrice, saleValue, secondPriceWinner,
        firstPricePayment]
  · have := h 0 ![high, low] low
    norm_num [Taxation.quasilinearUtility, firstPrice, saleValue, secondPriceWinner,
      firstPricePayment, Function.update_apply] at this

/-- **The reserve rule is not welfare-maximizing**, so its incentive compatibility cannot be read
off `VCG.isDominantStrategyIncentiveCompatible_groves` with this winner rule: at two low types,
selling to buyer `0` has welfare `1` and keeping the item has welfare `0`. -/
example :
    ¬ ∀ (θ : Fin 2 → Value) (a : Option (Fin 2)),
        VCG.welfare (VCG.ofTypes reserveValue θ) a ≤
          VCG.welfare (VCG.ofTypes reserveValue θ) (reserveWinner 3 θ) := by
  intro h
  have := h ![low, low] (some 0)
  norm_num [VCG.welfare, VCG.ofTypes, reserveValue, reserveWinner, Fin.sum_univ_two] at this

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
      IsDominantStrategyIncentiveCompatible (Taxation.quasilinearUtility reserveValue) (reserve 4) ∧
      IsExPostIndividuallyRational (Taxation.quasilinearUtility reserveValue) (reserve 4) := by
  refine ⟨?_, reserve_isDominantStrategyIncentiveCompatible 4,
    reserve_isExPostIndividuallyRational 4⟩
  rw [expect_eq]
  norm_num [reserveRevenue, reservePayment, reserveWinner]

/-! ### Exercise: a rare high value reverses the revenue ranking -/

/-- Each buyer independently has the high value with probability one tenth. -/
private noncomputable def rareMass (v : Value) : ℝ :=
  match v with
  | low => 9 / 10
  | high => 1 / 10

private noncomputable def rareMean (g : (Fin 2 → Value) → ℝ) : ℝ :=
  ∑ θ, (rareMass (θ 0) * rareMass (θ 1)) * g θ

private theorem rareMean_eq (g : (Fin 2 → Value) → ℝ) :
    rareMean g = (81 * g ![low, low] + 9 * g ![low, high] +
      9 * g ![high, low] + g ![high, high]) / 100 := by
  have hs : ∀ q : Value × Value, (finTwoArrowEquiv Value).symm q = ![q.1, q.2] := fun _ => rfl
  unfold rareMean
  rw [← (finTwoArrowEquiv Value).symm.sum_comp]
  simp only [Fintype.sum_prod_type, Value.sum_univ, hs, Matrix.cons_val_zero, Matrix.cons_val_one,
    rareMass]
  ring

/-- At high-value probability one tenth, posting a reserve of three earns less than second price. -/
theorem rareHigh_reverses_revenue :
    rareMean (fun _ => 1) = 1 ∧ rareMean (reserveRevenue 3) = 57 / 100 ∧
      rareMean secondPriceRevenue = 102 / 100 ∧ rareMean (reserveRevenue 3) <
        rareMean secondPriceRevenue := by
  simp only [rareMean_eq]
  norm_num [reserveRevenue, secondPriceRevenue, reservePayment, secondPricePayment, reserveWinner,
    secondPriceWinner, Fin.sum_univ_two]

end DomainsTest.Economics.MechanismDesign.TwoBidderReserve
