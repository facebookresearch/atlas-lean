/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import MathlibExt.GameTheory.MechanismDesign.GraphVertexPricing
import MathlibExt.GameTheory.MechanismDesign.SequentialPostedPrice
import Mathlib.Tactic.NormNum

set_option autoImplicit false
set_option relaxedAutoImplicit false

/-!
# Week 12: set and offer prices

Checked solutions for the known-demand pricing and sequential posted-price parts of week 12.
The graph algorithm, the library's variant of the Balcan–Blum random-cut algorithm (it returns
the orientation with higher whole-market revenue), runs on exact rationals and is evaluated by
the kernel. The unit-demand virtual-pricing part is in `VirtualPricing.lean`.
-/

namespace AlgorithmicMechanismDesign.Pricing

/-! ## Graph vertex pricing -/

section Graph

open MathlibExt.GameTheory.MechanismDesign.GraphVertexPricing

/-- Items `0, 1, 2`. Two customers on the edge `{0, 1}` with value `3` (a duplicate edge), a
singleton at `2` with value `2`, an edge `{1, 2}` with value `1`, and a singleton at `0` with
value `0`. -/
def market : List (Customer (Fin 3) ℚ) :=
  [⟨.pair 0 1 (by decide), 3⟩, ⟨.pair 0 1 (by decide), 3⟩, ⟨.single 2, 2⟩,
    ⟨.pair 1 2 (by decide), 1⟩, ⟨.single 0, 0⟩]

/-- **Exercise 12.1 (compute).** On the cut `{0}` the priced side sees at `0` the values
`[3, 3, 0]` and posts `3`; the complement orientation earns more, so the returned prices are
`(0, 3, 2)` with revenue `8`. Over all eight cuts the average revenue is `21/4`. -/
theorem ex12_1_cut :
    localValues market {0} 0 = [3, 3, 0] ∧ sidePrices market {0} 0 = 3 ∧
      revenue market (sidePrices market {0}) < revenue market (sidePrices market {0}ᶜ) ∧
      chosenPrices market {0} = ![0, 3, 2] ∧ cutRevenue market {0} = 8 := by
  decide +kernel

theorem ex12_1_expected :
    cutRevenue market ∅ = 2 ∧ cutRevenue market {2} = 3 ∧ expectedRevenue market = 21 / 4 := by
  decide +kernel

/-- Buying at equality: the zero-value singleton buys at price `0` and pays `0`. -/
theorem ex12_1_zero_price :
    (Demand.single (0 : Fin 3)).price (![0, 3, 2] : Fin 3 → ℚ) ≤ 0 ∧
      payment (![0, 3, 2] : Fin 3 → ℚ) ⟨.single 0, 0⟩ = 0 := by
  decide +kernel

/-- **Exercise 12.2 (prove).** Balcan–Blum Theorem 3.1 against a concrete nonnegative price
vector: `(3/2, 3/2, 2)` earns `8 ≤ 4 · 21/4`. -/
theorem ex12_2_factor_four :
    revenue market ![3 / 2, 3 / 2, 2] = 8 ∧
      revenue market ![3 / 2, 3 / 2, 2] ≤ 4 * expectedRevenue market :=
  ⟨by decide +kernel, revenue_le_four_mul_expectedRevenue market (by decide +kernel)⟩

/-- **Exercise 12.3 (refute).** The guarantee is about revenue, not welfare: the customers'
values total `9`, more than the `8` of these prices. -/
theorem ex12_3_not_welfare :
    (market.map Customer.value).sum = 9 ∧ revenue market ![3 / 2, 3 / 2, 2] < 9 := by
  decide +kernel

end Graph

/-! ## Sequential posted prices -/

section Posted

open Set MathlibExt.GameTheory.MechanismDesign.SequentialPostedPrice

/-- **Exercise 12.2 (prove), continued.** At price `3` the mechanism is DSIC for both tie
decisions. -/
theorem ex12_2_dsic :
    (mechanism (ι := Fin 2) 3 (Ici 3)).IsDSIC ∧ (mechanism (ι := Fin 2) 3 (Ioi 3)).IsDSIC :=
  ⟨mechanism_isDSIC (Ioi_subset_Ici_self) subset_rfl,
    mechanism_isDSIC subset_rfl (Ioi_subset_Ici_self)⟩

/-- **Exercise 12.3 (refute), continued.** Bids `3, 5` at price `3`: buying at equality sells
to the first bidder (welfare `3`); strict acceptance sells to the second (welfare `5`); revenue
is `3` either way. -/
theorem ex12_3_tie_decides_welfare :
    welfare (Ici (3 : ℝ)) ![3, 5] = 3 ∧ welfare (Ioi (3 : ℝ)) ![3, 5] = 5 ∧
      revenue 3 (Ici (3 : ℝ)) ![3, 5] = 3 ∧ revenue 3 (Ioi (3 : ℝ)) ![3, 5] = 3 := by
  refine ⟨by norm_num [welfare_fin_two], by norm_num [welfare_fin_two], ?_, ?_⟩ <;>
    rw [revenue_eq] <;> simp only [Fin.exists_fin_two] <;> norm_num

/-- A price read from the own report is not a posted price: charging half the own bid for
sure service rewards bidding `0`. -/
theorem ex12_3_own_report :
    ¬ DSIC (fun (_ : Fin 1 → ℝ) _ ↦ (1 : ℝ)) (fun b i ↦ b i / 2) := by
  intro h
  have := h 0 4 0 (fun _ ↦ 0) (by norm_num) (by norm_num) (by simp)
  simp at this
  norm_num at this

end Posted

end AlgorithmicMechanismDesign.Pricing
