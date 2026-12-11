/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Algorithms.Lean.Approximation.KnapsackFPTAS
import Mathlib.Data.Nat.Cast.Order.Field
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity

@[expose] public section

/-!
# Tests for the knapsack FPTAS

The tests run the word-RAM implementation `approx` on the instance `(3, 5), (2, 3), (2, 3)` with
capacity `4`, whose optimum is `6`. At `ε = 1/2` the rounded profits are `6, 3, 3`, the rounded
optimum `6` is reached both by the heavy item and by the two light ones, the dynamic program
keeps the lighter witness (the heavy item, true value `5`), and `5 ≥ (1 - 1/2) * 6`. At
`ε = 1/10` the scale `ε M / n = 1/6` is below `1`, the rounded profits are `30, 18, 18`, and the
exact optimum is found. The general theorems are instantiated on this instance, including the
input encoding, its length and the operand widths.

Three wrong variants are refuted on concrete inputs:
* rounding by the natural number `⌊ε M / n⌋₊`, which is `0` here, makes every rounded profit
  `0`, so the empty set is optimal for the rounded profits and loses everything;
* taking `M` over all items, including one that does not fit, rounds the profits of the items
  that fit to `0`, and the dynamic program then returns the empty set;
* rounding does not shrink the capacity: the capacity-indexed program costs `n (W + 1) + n` on
  the rounded instance as on the original one.

Negative controls and boundary inputs: `ε = 0` and `ε = -1/2` return the empty set although the
optimum is `6`, so the hypothesis `0 < ε` of `approx_correct` cannot be dropped; `ε = 3/2` and
`ε = 5` (where the guarantee is vacuous) still return feasible sets; capacity `0` with a
zero-weight item of positive value has `M > 0`; values of size `2 ^ 70` are handled exactly;
the empty input, only zero values, and nothing fitting return the empty set.

The final section checks what can go wrong when an item does not fit, when `M = 0`, or when a
fitting item's value exceeds the supplied `M`. It also distinguishes the end of a framed item
from the end of the input, tests opposite signed accuracies, and counts the cells of a concrete
table at `ε = 8`.
-/

namespace CSLibExtTest.Algorithms.Lean.Approximation.KnapsackFPTAS

open Cslib.Algorithms.Lean.TimeM
open Cslib.Algorithms.Lean.TimeM.Knapsack
open Cslib.Algorithms.Lean.TimeM.Knapsack.FPTAS

/-- The instance `(3, 5), (2, 3), (2, 3)` as (weight, value) pairs. -/
def three : List Item := [⟨3, 5⟩, ⟨2, 3⟩, ⟨2, 3⟩]

/-- Its optimum at capacity `4` is `6`. -/
example : optVal (fun i => (three.get i).weight) (fun i => (three.get i).value) 4 = 6 := by
  decide +kernel

/-- The largest value of an item that fits is `5`. -/
example : fitMax 4 three = 5 := by decide +kernel

/-! ### `ε = 1/2` -/

/-- `ε = 1/2` is `1 / 2` in lowest terms. -/
example : (1 / 2 : ℚ).num = 1 ∧ (1 / 2 : ℚ).den = 2 := by decide +kernel

/-- Rounded profits `⌊3 · 2 · v / (1 · 5)⌋`: `6, 3, 3`. -/
example : three.map (scaledProfit (1 / 2) 3 4 5) = [6, 3, 3] := by decide +kernel

/-- `scaledProfit_eq_floor` at the heavy item: `⌊3 · 5 / ((1/2) · 5)⌋₊ = 6`. -/
example : scaledProfit (1 / 2) 3 4 5 ⟨3, 5⟩ = ⌊((3 * 5 : ℕ) : ℚ) / ((1 / 2) * (5 : ℕ))⌋₊ :=
  scaledProfit_eq_floor (by norm_num) 3 4 (by norm_num) (by norm_num)

/-- The FPTAS keeps the heavy item: its rounded profit `6` ties with the two light items, and
it is lighter. -/
example : (approx (1 / 2) three 4).ret.chosen.image Fin.val = ({0} : Finset ℕ) := by
  decide +kernel

example : (approx (1 / 2) three 4).ret.value = 5 := by decide +kernel

/-- The guarantee `(1 - ε) OPT ≤ v(S)` at this instance: `3 ≤ 5`. -/
example : (1 - 1 / 2 : ℚ) * 6 ≤ (approx (1 / 2) three 4).ret.value := by
  have h := approx_optVal (ε := 1 / 2) (by norm_num) three 4
  have hopt : optVal (fun i => (three.get i).weight) (fun i => (three.get i).value) 4 = 6 := by
    decide +kernel
  rw [hopt] at h
  exact_mod_cast h

/-- The bound is relative, not exact: the returned value `5` is below the optimum `6`. -/
example : (approx (1 / 2) three 4).ret.value < 6 := by decide +kernel

/-- Rounding error at the light item, with `μ = (1/2) · 5 / 3 = 5/6`: `5/6 · 3 ≤ 3 < 5/6 · 4`. -/
example : (1 / 2 : ℚ) * (5 : ℕ) / (3 : ℕ) * scaledProfit (1 / 2) 3 4 5 ⟨2, 3⟩ ≤ (3 : ℕ) ∧
    ((3 : ℕ) : ℚ) < (1 / 2 : ℚ) * (5 : ℕ) / (3 : ℕ) * (scaledProfit (1 / 2) 3 4 5 ⟨2, 3⟩ + 1) :=
  scaledProfit_error (by norm_num) (by norm_num) 4 (by norm_num) (x := ⟨2, 3⟩) (by norm_num)

/-- The rounded profit sum `12` is at most `n² / ε = 18`. -/
example : ProfitDP.profitTotal (roundedAt (1 / 2) three 4) three.length = 12 := by
  decide +kernel

example : (ProfitDP.profitTotal (roundedAt (1 / 2) three 4) three.length : ℚ) ≤
    (three.length : ℚ) ^ 2 / (1 / 2) :=
  (sum_scaledProfit_le (by norm_num) three 4 (by decide +kernel)).2

/-- The two bounds of `sum_scaledProfit_le` are separate: at `ε = 2/3` the natural-number bound
`n ⌊n b / a⌋ = 3 · ⌊9 / 2⌋ = 12` is below the rational bound `n² / ε = 27 / 2`. -/
example : ProfitDP.profitTotal (roundedAt (2 / 3) three 4) three.length ≤ 12 :=
  (sum_scaledProfit_le (by norm_num) three 4 (by decide +kernel)).1.trans (by decide +kernel)

/-- The run takes `520` instructions, within the bound
`14 · 4 · 13 + 41 · 3 + 9 = 860` of `approx_time_le_profit`. -/
example : (approx (1 / 2) three 4).time = 520 := by decide +kernel

example : (approx (1 / 2) three 4).time ≤ 860 := by
  have h := approx_time_le_profit (1 / 2) three 4
  have hP : ProfitDP.profitTotal (roundedAt (1 / 2) three 4) three.length = 12 := by
    decide +kernel
  rw [hP] at h
  exact h

/-- The cubic bound `106 n³ / ε + 1 = 5725`. -/
example : ((approx (1 / 2) three 4).time : ℚ) ≤ 106 * (three.length : ℚ) ^ 3 / (1 / 2) + 1 :=
  approx_time_le_cubic (by norm_num) (by norm_num) three 4

/-- **The input encoding.** It decodes back to `((1, 2), (4, [(3, 5), (2, 3), (2, 3)]))`, and its
length is `4 · 1 + 2 · 2 + 4 + 2 · 3 + (17 + 15 + 15) = 65`. -/
example : (encodeInput (1 / 2) three 4).length = 65 := by decide +kernel

example : (encodeInput (1 / 2) three 4).length = 65 := by
  rw [length_encodeInput]
  decide +kernel

example : MetaMathlibExt.BitstringEncoding.bitDecode (encodeInput (1 / 2) three 4) =
    some ((1, 2), (4, [(3, 5), (2, 3), (2, 3)])) :=
  (decode_encodeInput (1 / 2) three 4).trans (by decide +kernel)

/-- Operand widths: the word bound of the rounded profits, `4 · 13 + 7 + 11 + 4 = 74`, is below
`2 ^ 65`. -/
example : ProfitDP.wordBound (roundedAt (1 / 2) three 4) three 4 = 74 := by decide +kernel

example : ProfitDP.wordBound (roundedAt (1 / 2) three 4) three 4 <
    2 ^ (encodeInput (1 / 2) three 4).length :=
  (approx_operands_lt (by norm_num) three 4).2.2.2.2.2.2.2.2

/-- The rounded profit array that `approx` writes for `three` at `ε = 1/2` is `#[6, 3, 3]`, and
the run of `solveCore` on it is within `2 ^ 65 - 1`; its largest table cell is `7`. -/
example : (roundAll (ProfitDP.loadItems #[] #[] three).ret.1
    (ProfitDP.loadItems #[] #[] three).ret.2 4
    ((ProfitDP.loadItems #[] #[] three).ret.1.size * (1 / 2 : ℚ).den)
    ((1 / 2 : ℚ).num.toNat * fitMax 4 three) (ProfitDP.loadItems #[] #[] three).ret.1.size).ret =
    #[6, 3, 3] := by
  decide +kernel

example : ProfitDP.RunWithin (ProfitDP.loadItems #[] #[] three).ret.1
    (roundAll (ProfitDP.loadItems #[] #[] three).ret.1 (ProfitDP.loadItems #[] #[] three).ret.2 4
      ((ProfitDP.loadItems #[] #[] three).ret.1.size * (1 / 2 : ℚ).den)
      ((1 / 2 : ℚ).num.toNat * fitMax 4 three) (ProfitDP.loadItems #[] #[] three).ret.1.size).ret
    (ProfitDP.loadItems #[] #[] three).ret.2 4 (2 ^ (encodeInput (1 / 2) three 4).length - 1) :=
  (approx_run_width_lt (by norm_num) three 4).2

example : ((ProfitDP.buildTable #[3, 2, 2] #[6, 3, 3] 12 3).ret[3]?.getD #[])[12]?.getD none =
    some 7 := by
  decide +kernel

/-- Every intermediate maximum of `maxFit` is below `2 ^ 65`. -/
example : ∀ k ≤ three.length, fitMaxN 4 three k < 2 ^ (encodeInput (1 / 2) three 4).length :=
  (approx_run_width_lt (by norm_num) three 4).1

/-! ### `ε = 1/10`: scale below one -/

/-- The scale `ε M / n = (1/10) · 5 / 3 = 1/6` is below `1`. -/
example : (1 / 10 : ℚ) * 5 / 3 < 1 := by norm_num

/-- Rounded profits `⌊3 · 10 · v / 5⌋ = 6 v`: `30, 18, 18`. -/
example : three.map (scaledProfit (1 / 10) 3 4 5) = [30, 18, 18] := by decide +kernel

/-- The exact optimum is found: both light items, value `6`. -/
example : (approx (1 / 10) three 4).ret.chosen.image Fin.val = ({1, 2} : Finset ℕ) := by
  decide +kernel

example : (approx (1 / 10) three 4).ret.value = 6 := by decide +kernel

/-! ### Wrong variants -/

/-- **Natural-number scale.** `⌊ε M / n⌋₊ = ⌊(1/2) · 5 / 3⌋₊ = 0`. -/
example : ⌊(1 / 2 : ℚ) * 5 / 3⌋₊ = 0 := Nat.floor_eq_zero.mpr (by norm_num)

/-- With the scale `0`, every rounded profit `v / 0` is `0`, so the empty set is optimal for
the rounded profits among the feasible sets ... -/
example : ∀ T : Finset (Fin three.length), Feasible three 4 T →
    ∑ i ∈ T, (three.get i).value / 0 ≤ ∑ i ∈ (∅ : Finset (Fin three.length)),
      (three.get i).value / 0 := by
  intro T _
  simp

/-- ... and it violates `(1 - ε) OPT ≤ v(S)`: `(1 - 1/2) · 6 = 3 > 0`. -/
example : ¬ ((1 - 1 / 2 : ℚ) * 6 ≤ (totalValue three ∅ : ℚ)) := by
  simp only [totalValue, Finset.sum_empty, Nat.cast_zero]
  norm_num

/-- **Largest item that does not fit.** A heavy item of value `1000` does not fit capacity `2`;
the two light items of value `1` both fit. -/
def heavy : List Item := [⟨1, 1⟩, ⟨1, 1⟩, ⟨10, 1000⟩]

/-- With `M = 1000` taken over all items, the rounded profits of the items that fit are
`⌊1 · 3 · 2 / 1000⌋ = 0` ... -/
example : heavy.map (scaledProfit (1 / 2) 3 2 1000) = [0, 0, 0] := by decide +kernel

/-- ... so the dynamic program on those profits returns the empty set, of value `0`, while the
optimum is `2`. -/
example : (ProfitDP.solveCore heavy #[1, 1, 10] #[0, 0, 0] #[1, 1, 1000] 2 rfl).ret.value = 0 := by
  decide +kernel

example : optVal (fun i => (heavy.get i).weight) (fun i => (heavy.get i).value) 2 = 2 := by
  decide +kernel

/-- `approx` takes `M` over the items that fit, `M = 1`, and returns both light items. -/
example : fitMax 2 heavy = 1 := by decide +kernel

example : (approx (1 / 2) heavy 2).ret.value = 2 := by decide +kernel

/-- **Rounding does not shrink the capacity.** Rounding replaces the values and keeps the weights
and the capacity, so the capacity-indexed program costs `n (W + 1) + n` on the rounded instance
exactly as on the original one. -/
example (ε : ℚ) (items : List Item) (W : Nat) :
    (Knapsack.solve (items.map fun x =>
        ⟨x.weight, scaledProfit ε items.length W (fitMax W items) x⟩) W).time =
      (Knapsack.solve items W).time := by
  rw [Knapsack.solve_time, Knapsack.solve_time, List.length_map]

/-! ### Negative controls and boundary inputs -/

/-- **`ε = 0`.** The numerator is `0`, so the divisor `a M` is `0` and every rounded profit is
`0`: the empty set is returned although the optimum is `6`, and `(1 - 0) · 6 ≤ 0` fails. The
hypothesis `0 < ε` of `approx_correct` is necessary. -/
example : (approx 0 three 4).ret.value = 0 := by decide +kernel

example : ¬ ((1 - 0 : ℚ) * 6 ≤ ((approx 0 three 4).ret.value : ℚ)) := by
  have : (approx 0 three 4).ret.value = 0 := by decide +kernel
  rw [this]
  norm_num

/-- **`ε = -1/2`.** `ε.num.toNat = 0` again: the empty set. -/
example : (approx (-1 / 2) three 4).ret.value = 0 := by decide +kernel

/-- **`ε = 3/2`.** The guarantee is vacuous, and the output is still feasible: the heavy item. -/
example : (approx (3 / 2) three 4).ret.chosen.image Fin.val = ({0} : Finset ℕ) := by
  decide +kernel

example : Feasible three 4 (approx (3 / 2) three 4).ret.chosen :=
  (approx_correct (by norm_num) three 4).1

/-- **`ε = 5`.** All rounded profits are `0` and the empty set is returned, which the guarantee
`(1 - 5) · 6 ≤ 0` allows. -/
example : (approx 5 three 4).ret.value = 0 := by decide +kernel

example : (1 - 5 : ℚ) * 6 ≤ ((approx 5 three 4).ret.value : ℚ) := by
  have : (approx 5 three 4).ret.value = 0 := by decide +kernel
  rw [this]
  norm_num

/-- **Zero capacity, zero-weight item of positive value.** `M = 5 > 0`, and the zero-weight item
is returned. -/
example : fitMax 0 [⟨0, 5⟩, ⟨1, 7⟩] = 5 := by decide +kernel

example : (approx (1 / 2) [⟨0, 5⟩, ⟨1, 7⟩] 0).ret.chosen.image Fin.val = ({0} : Finset ℕ) := by
  decide +kernel

/-- **Large values.** Values of size `2 ^ 70`: the two light items, of total value
`2 ^ 71 - 1`, beat the heavy item of value `2 ^ 70`. -/
def big : List Item := [⟨1, 2 ^ 70⟩, ⟨1, 2 ^ 70 - 1⟩, ⟨2, 2 ^ 70⟩]

example : (approx (1 / 2) big 2).ret.value = 2 ^ 71 - 1 := by decide +kernel

example : (approx (1 / 2) big 2).ret.chosen.image Fin.val = ({0, 1} : Finset ℕ) := by
  decide +kernel

/-- The empty input. -/
example : (approx (1 / 2) [] 5).ret.value = 0 := by decide +kernel

example : (approx (1 / 2) ([] : List Item) 5).time = 1 := by decide +kernel

/-- Only zero values: `M = 0` and the empty set is returned. -/
example : (approx (1 / 3) [⟨1, 0⟩, ⟨2, 0⟩] 5).ret.chosen = ∅ := by decide +kernel

/-- Nothing fits: `M = 0`, after loading and scanning the two items (`5 · 2 + 6 · 2 + 1 = 23`
instructions). -/
example : (approx (1 / 3) [⟨6, 4⟩, ⟨7, 9⟩] 5).ret.value = 0 := by decide +kernel

example : (approx (1 / 3) [⟨6, 4⟩, ⟨7, 9⟩] 5).time = 23 := by decide +kernel

/-! ### The general theorems -/

example (ε : ℚ) (hε : 0 < ε) (items : List Item) (W : Nat) (T : Finset (Fin items.length))
    (hT : Feasible items W T) :
    (1 - ε) * (totalValue items T : ℚ) ≤ (approx ε items W).ret.value :=
  (approx_correct hε items W).2.2 T hT

example (ε : ℚ) (hε : 0 < ε) (items : List Item) (W : Nat) :
    Feasible items W (approx ε items W).ret.chosen :=
  (approx_correct hε items W).1

example (items : List Item) (W : Nat) :
    fitMax W items ≤
      optVal (fun i => (items.get i).weight) (fun i => (items.get i).value) W :=
  fitMax_le_optVal items W

example (ε : ℚ) (hε : 0 < ε) (hε1 : ε ≤ 1) (items : List Item) (W : Nat) :
    ((approx ε items W).time : ℚ) ≤ 106 * ((encodeInput ε items W).length : ℚ) ^ 3 / ε + 1 :=
  approx_time_le_length hε hε1 items W

/-! ### Rounding changes the choice within the guarantee -/

/-- The instance `(3, 50), (4, 60), (5, 70), (2, 33), (6, 85)`. -/
def five : List Item := [⟨3, 50⟩, ⟨4, 60⟩, ⟨5, 70⟩, ⟨2, 33⟩, ⟨6, 85⟩]

/-- At `ε = 1/2` and capacity `10`: `n = 5`, `M = 85`, rounded profits `5, 7, 8, 3, 10` with
total `33 ≤ n² / ε = 50`. -/
theorem fiveItems_rounded_profits :
    fitMax 10 five = 85 ∧ five.map (scaledProfit (1 / 2) 5 10 85) = [5, 7, 8, 3, 10] ∧
      ProfitDP.profitTotal (roundedAt (1 / 2) five 10) five.length = 33 := by
  decide +kernel

/-- **Rounding changes the choice.** The scheme returns positions `1` and `4`, of true value
`145`; the optimum is `153`; the loss `8` is within `ε · OPT = 76.5`. -/
theorem fiveItems_approx_loses_eight :
    (approx (1 / 2) five 10).ret.chosen.image Fin.val = ({1, 4} : Finset ℕ) ∧
      (approx (1 / 2) five 10).ret.value = 145 ∧
      optVal (fun i => (five.get i).weight) (fun i => (five.get i).value) 10 = 153 := by
  decide +kernel

theorem fiveItems_loss_le_eps_opt : ((153 - 145 : ℕ) : ℚ) ≤ (1 / 2) * 153 := by norm_num

/-- Three items `(1, 1)`. -/
def units : List Item := [⟨1, 1⟩, ⟨1, 1⟩, ⟨1, 1⟩]

/-- **A natural-number divisor can be zero.** For three `(1, 1)` items, capacity `2` and `ε = 1/2`,
the natural divisor `⌊ε M / n⌋₊ = ⌊1/6⌋₊` is `0`, so every rounded value `v / 0` is `0` and the
empty set is rounded-optimal; its value `0` is below `(1 - ε) · OPT = 1`. -/
theorem natural_floor_divisor_loses_everything :
    ⌊(1 / 2 : ℚ) * (fitMax 2 units : ℚ) / units.length⌋₊ = 0 ∧
      (∀ T : Finset (Fin units.length), Feasible units 2 T →
        ∑ i ∈ T, (units.get i).value / 0 ≤
          ∑ i ∈ (∅ : Finset (Fin units.length)), (units.get i).value / 0) ∧
      optVal (fun i => (units.get i).weight) (fun i => (units.get i).value) 2 = 2 ∧
      ¬ ((1 - 1 / 2 : ℚ) * 2 ≤ (totalValue units ∅ : ℚ)) := by
  refine ⟨Nat.floor_eq_zero.mpr ?_, fun T _ => by simp, by decide +kernel, ?_⟩
  · have : fitMax 2 units = 1 := by decide +kernel
    rw [this]
    norm_num [units]
  · simp only [totalValue, Finset.sum_empty, Nat.cast_zero]
    norm_num

/-- **A scale below one enlarges the profits.** The exact scheme instead enlarges the values when
the scale `1/6` is below `1`: each rounded profit is `6`, and it returns two items, the optimum. -/
theorem scale_below_one_enlarges_profits :
    units.map (scaledProfit (1 / 2) 3 2 1) = [6, 6, 6] ∧
      (approx (1 / 2) units 2).ret.value = 2 := by
  decide +kernel

/-- Items `(10, 100), (1, 1)`. -/
def heavyLight : List Item := [⟨10, 100⟩, ⟨1, 1⟩]

/-- **The largest value must be taken over the items that fit.** With capacity `5`, `ε = 1/2` and `M
= 100` taken over all items, the only feasible item rounds to `⌊1 · 2 · 2 / (1 · 100)⌋ = 0`, and the
profit table on those profits returns value `0`, below `(1 - ε) · OPT = 1/2`. With the filter, `M =
1` and the scheme returns the feasible item. -/
theorem largest_value_over_unfit_items_rounds_to_zero :
    scaledProfit (1 / 2) 2 5 100 ⟨1, 1⟩ = 0 ∧
      (ProfitDP.solveCore heavyLight #[10, 1] #[0, 0] #[100, 1] 5 rfl).ret.value = 0 ∧
      optVal (fun i => (heavyLight.get i).weight) (fun i => (heavyLight.get i).value) 5 = 1 ∧
      fitMax 5 heavyLight = 1 ∧ (approx (1 / 2) heavyLight 5).ret.value = 1 := by
  decide +kernel

/-- **Rounding keeps the capacity cost.** Rounding leaves the weights and the capacity unchanged, so
the capacity-indexed program costs the same on the rounded instance. -/
theorem rounding_keeps_capacity_cost (ε : ℚ) (items : List Item) (W : Nat) :
    (Knapsack.solve (items.map fun x =>
        ⟨x.weight, scaledProfit ε items.length W (fitMax W items) x⟩) W).time =
      (Knapsack.solve items W).time := by
  rw [Knapsack.solve_time, Knapsack.solve_time, List.length_map]

/-- **A natural-number divisor suffices when the scale is at least one.** If
$\varepsilon M / n \ge 1$, then every feasible set $S$ that is optimal for
the values rounded down by the natural divisor $K = \lfloor \varepsilon M / n \rfloor$ satisfies
$(1 - \varepsilon)\,\mathrm{OPT} \le v(S)$, by `optVal_le_add_of_scaledOpt`. -/
theorem natural_divisor_guarantee {ε : ℚ} (hε : 0 < ε) (items : List Item) (W : Nat)
    (hscale : 1 ≤ ε * (fitMax W items : ℚ) / items.length) (S : Finset (Fin items.length))
    (hSmax : ∀ T : Finset (Fin items.length), Feasible items W T →
      ∑ i ∈ T, (items.get i).value / ⌊ε * (fitMax W items : ℚ) / items.length⌋₊ ≤
        ∑ i ∈ S, (items.get i).value / ⌊ε * (fitMax W items : ℚ) / items.length⌋₊) :
    (1 - ε) * (optVal (fun i => (items.get i).weight) (fun i => (items.get i).value) W : ℚ) ≤
      totalValue items S := by
  set x : ℚ := ε * (fitMax W items : ℚ) / items.length
  set K := ⌊x⌋₊
  have hK : 1 ≤ K := Nat.le_floor (by simpa using hscale)
  have hn : (items.length : ℚ) ≠ 0 := by
    intro h0
    have : (1 : ℚ) ≤ 0 := by simpa [x, h0] using hscale
    linarith
  have hKx : (K : ℚ) ≤ x := Nat.floor_le (by linarith)
  have h := optVal_le_add_of_scaledOpt (fun i => (items.get i).weight)
    (fun i => (items.get i).value) W K (by omega) (fun T hT => hSmax T hT)
  have hM := fitMax_le_optVal items W
  set OPT := optVal (fun i => (items.get i).weight) (fun i => (items.get i).value) W
  have h' : (OPT : ℚ) ≤ totalValue items S + items.length * K := by exact_mod_cast h
  have hnx : (items.length : ℚ) * x = ε * fitMax W items := by
    simp only [x]; field_simp
  have hnK : (items.length : ℚ) * K ≤ ε * fitMax W items := by
    rw [← hnx]; exact mul_le_mul_of_nonneg_left hKx (by positivity)
  have hεM : ε * (fitMax W items : ℚ) ≤ ε * OPT :=
    mul_le_mul_of_nonneg_left (by exact_mod_cast hM) hε.le
  linarith

/-- **The natural divisor bounds a fitting item's rounded value.** Let $M$ be the largest fitting
value and $n$ the input length in items. If $\varepsilon > 0$ and $\varepsilon M/n \ge 1$, dividing
the item's value by $\lfloor\varepsilon M/n\rfloor$ in the naturals gives at most
$2n/\varepsilon$. This is a bound on one item's profit, not on the number of table cells. -/
theorem natural_divisor_rounded_le {ε : ℚ} (hε : 0 < ε) (items : List Item) (W : Nat)
    (hscale : 1 ≤ ε * (fitMax W items : ℚ) / items.length) (i : Fin items.length)
    (hi : (items.get i).weight ≤ W) :
    (((items.get i).value / ⌊ε * (fitMax W items : ℚ) / items.length⌋₊ : ℕ) : ℚ) ≤
      2 * items.length / ε := by
  set x : ℚ := ε * (fitMax W items : ℚ) / items.length
  set K := ⌊x⌋₊
  have hK : 1 ≤ K := Nat.le_floor (by simpa using hscale)
  have hKpos : (0 : ℚ) < K := by exact_mod_cast hK
  have hn : (0 : ℚ) < items.length := by
    rcases (Nat.cast_nonneg items.length : (0 : ℚ) ≤ _).lt_or_eq with h | h
    · exact h
    · have : (1 : ℚ) ≤ 0 := by simpa [x, ← h] using hscale
      linarith
  have hx2 : x ≤ 2 * K := by
    have := Nat.lt_floor_add_one x
    have : (1 : ℚ) ≤ K := by exact_mod_cast hK
    linarith
  have hv : ((items.get i).value : ℚ) ≤ fitMax W items := by
    exact_mod_cast value_le_fitMax W items i hi
  have hnx : (items.length : ℚ) * x = ε * fitMax W items := by
    simp only [x]; field_simp
  calc (((items.get i).value / K : ℕ) : ℚ) ≤ ((items.get i).value : ℚ) / K := Nat.cast_div_le
    _ ≤ 2 * items.length / ε := by
        rw [div_le_div_iff₀ hKpos hε]
        nlinarith [mul_le_mul_of_nonneg_left hv hε.le, mul_le_mul_of_nonneg_left hx2 hn.le]

/-! ### Rejected unrestricted forms of the claims -/

/-- **The rounding error bound needs a fitting item.** With capacity `1`, items `(1, 1), (2, 10)`
and `ε = 1/2`, `M = 1` and the second item does not fit, so its rounded profit is `0`, and the
upper bound of `scaledProfit_error` would say `10 < 1/4`. -/
theorem scaledProfit_error_needs_fit :
    fitMax 1 [⟨1, 1⟩, ⟨2, 10⟩] = 1 ∧ scaledProfit (1 / 2) 2 1 1 ⟨2, 10⟩ = 0 ∧
      ¬ ((10 : ℕ) : ℚ) < (1 / 2 : ℚ) * (1 : ℕ) / (2 : ℕ) *
        (scaledProfit (1 / 2) 2 1 1 ⟨2, 10⟩ + 1) := by
  refine ⟨by decide +kernel, by decide +kernel, ?_⟩
  rw [show scaledProfit (1 / 2) 2 1 1 ⟨2, 10⟩ = 0 by decide +kernel]
  norm_num

/-- **The rounding error bound needs `M > 0`.** One fitting item of value `0` has `M = 0`, so the
scale `ε M / n` is `0` and the upper bound would say `0 < 0`. -/
theorem scaledProfit_error_needs_pos_max :
    fitMax 1 [⟨1, 0⟩] = 0 ∧
      ¬ ((0 : ℕ) : ℚ) < (1 / 2 : ℚ) * (0 : ℕ) / (1 : ℕ) *
        (scaledProfit (1 / 2) 1 1 0 ⟨1, 0⟩ + 1) := by
  refine ⟨by decide +kernel, ?_⟩
  norm_num

/-- **The profit bound needs the value bound.** With `n = W = ε = M = 1`, the fitting item `(1, 2)`
has rounded profit `2`, above `⌊n b / a⌋ = 1`: `scaledProfit_le` needs a fitting item's value to
be at most `M`. -/
theorem scaledProfit_le_needs_value_bound :
    scaledProfit 1 1 1 1 ⟨1, 2⟩ = 2 ∧
      ¬ scaledProfit 1 1 1 1 ⟨1, 2⟩ ≤ 1 * (1 : ℚ).den / (1 : ℚ).num.toNat := by
  decide +kernel

/-- **The encoding is not self-delimiting.** For every accuracy, capacity and item, the encoding
with no items is a strict prefix of the encoding with that one item: the item list has neither a
count nor a terminator. -/
theorem encodeInput_nil_strict_prefix (ε : ℚ) (W : Nat) (x : Item) :
    encodeInput ε [] W <+: encodeInput ε [x] W ∧ encodeInput ε [] W ≠ encodeInput ε [x] W := by
  have h : encodeInput ε [x] W = encodeInput ε [] W ++
      MetaMathlibExt.BitstringEncoding.delimit
        (MetaMathlibExt.BitstringEncoding.bitEncode (x.weight, x.value)) := by
    change MetaMathlibExt.BitstringEncoding.delimit
          (MetaMathlibExt.BitstringEncoding.bitEncode (ε.num.natAbs, ε.den)) ++
        (MetaMathlibExt.BitstringEncoding.delimit (MetaMathlibExt.BitstringEncoding.bitEncode W) ++
          ((([(x.weight, x.value)] : List (ℕ × ℕ)).map
            MetaMathlibExt.BitstringEncoding.bitEncode).map
              MetaMathlibExt.BitstringEncoding.delimit).flatten) =
      MetaMathlibExt.BitstringEncoding.delimit
          (MetaMathlibExt.BitstringEncoding.bitEncode (ε.num.natAbs, ε.den)) ++
        (MetaMathlibExt.BitstringEncoding.delimit (MetaMathlibExt.BitstringEncoding.bitEncode W) ++
          ((([] : List (ℕ × ℕ)).map MetaMathlibExt.BitstringEncoding.bitEncode).map
            MetaMathlibExt.BitstringEncoding.delimit).flatten) ++
        MetaMathlibExt.BitstringEncoding.delimit
          (MetaMathlibExt.BitstringEncoding.bitEncode (x.weight, x.value))
    simp
  refine ⟨⟨_, h.symm⟩, fun he => ?_⟩
  have hl := congrArg List.length h
  rw [← he, List.length_append, MetaMathlibExt.BitstringEncoding.length_delimit] at hl
  omega

/-- The same on a concrete input, by evaluation: at `ε = 1/2` and capacity `4`. -/
example : (encodeInput (1 / 2) [] 4).isPrefixOf (encodeInput (1 / 2) [⟨1, 1⟩] 4) = true ∧
    encodeInput (1 / 2) [] 4 ≠ encodeInput (1 / 2) [⟨1, 1⟩] 4 := by
  decide +kernel

/-- **The encoding carries the absolute value of the numerator.** `ε = -1/2` and `ε = 1/2` have
the same encoding, which decodes to numerator magnitude `1` and does not recover its sign. -/
theorem encodeInput_abs_numerator :
    encodeInput (-1 / 2) three 4 = encodeInput (1 / 2) three 4 ∧ (-1 / 2 : ℚ).num = -1 ∧
      MetaMathlibExt.BitstringEncoding.bitDecode (encodeInput (-1 / 2) three 4) =
        some ((1, 2), (4, [(3, 5), (2, 3), (2, 3)])) :=
  ⟨by decide +kernel, by decide +kernel,
    (decode_encodeInput (-1 / 2) three 4).trans (by decide +kernel)⟩

/-- Two unit items with capacity `2`. -/
def unitPair : List Item := [⟨1, 1⟩, ⟨1, 1⟩]

/-- **Three table cells at accuracy eight.** With `n = 2` unit items and capacity `2`, the
natural divisor is `4`. Both natural-divisor rounding and `scaledProfit` give `[0, 0]`.
The dense table has three rows of one cell, whereas `n³ / ε = 1`. -/
theorem two_unit_items_three_cells :
    fitMax 2 unitPair = 1 ∧ (1 : ℚ) ≤ 8 * (fitMax 2 unitPair : ℚ) / unitPair.length ∧
      unitPair.map (fun x => x.value / ⌊(8 : ℚ) * (fitMax 2 unitPair : ℚ) / unitPair.length⌋₊) =
        [0, 0] ∧
      unitPair.map (scaledProfit 8 2 2 1) = [0, 0] ∧
      (ProfitDP.buildTable #[1, 1] #[0, 0] 0 2).ret.map (·.size) = #[1, 1, 1] ∧
      (unitPair.length : ℚ) ^ 3 / 8 = 1 := by
  refine ⟨by decide +kernel, ?_, by decide +kernel, by decide +kernel, by decide +kernel, ?_⟩
  · rw [show fitMax 2 unitPair = 1 by decide +kernel]
    norm_num [unitPair]
  · norm_num [unitPair]

end CSLibExtTest.Algorithms.Lean.Approximation.KnapsackFPTAS
