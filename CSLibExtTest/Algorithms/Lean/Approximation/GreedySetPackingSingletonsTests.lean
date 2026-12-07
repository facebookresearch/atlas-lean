/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Algorithms.Lean.Approximation.GreedySetPackingSingletons
public import Mathlib.Data.Fin.VecNotation
import all Mathlib.Data.List.Sort

@[expose] public section

/-!
# Tests for greedy set packing on singleton bundles

The greedy allocation is run, by kernel evaluation, on five single-good bids over four goods:
two bids for good `0`, two equal bids for good `1`, a bid of value zero for good `2`, and none
for good `3`. It accepts the best bid for each requested good, and the optimality theorem bounds
every packing by its value `7`; an exhaustive check over all `32` sets of bids agrees. A single
bid of negative value shows that the nonnegativity hypothesis is needed, and a bid for two goods
shows that the size-one hypothesis is needed.
-/

namespace CSLibExtTest.Algorithms.Lean.Approximation.GreedySetPackingSingletons

open Cslib.Algorithms.Lean.Approximation.GreedySetPacking

/-- The good each bid asks for: good `0` twice, good `1` twice, good `2` once, good `3` never. -/
def good : Fin 5 → Fin 4 := ![0, 0, 1, 1, 2]

/-- The values of the five bids. -/
def val : Fin 5 → ℚ := ![3, 5, 2, 2, 0]

/-- The singleton bundles of the five bids. -/
def bundle (i : Fin 5) : Finset (Fin 4) := {good i}

example : greedyOrder (sqrtDensityKey bundle val) = [1, 0, 2, 3, 4] := by decide +kernel

/-- The greedy allocation takes the better bid for good `0`, the first of the two equal bids for
good `1` and the bid of value zero for good `2`. -/
example : greedyPacking bundle val = {1, 2, 4} ∧ ∑ w ∈ greedyPacking bundle val, val w = 7 := by
  decide +kernel

/-- Optimality applied to the instance: every packing is worth at most the greedy value. -/
example {T : Finset (Fin 5)} (hT : IsPacking bundle T) :
    ∑ j ∈ T, val j ≤ ∑ w ∈ greedyPacking bundle val, val w :=
  sum_le_sum_greedyPacking_singleton good val (by decide +kernel) hT

/-- An exhaustive check, independent of the theorem: no packing is worth more than `7`. -/
example : ∀ T : Finset (Fin 5), IsPacking bundle T → ∑ j ∈ T, val j ≤ 7 := by decide +kernel

/-- The greedy value is the largest value of a packing. -/
example : IsGreatest ((fun T => ∑ j ∈ T, val j) '' {T | IsPacking bundle T}) 7 := by
  have h := isGreatest_sum_greedyPacking_of_card_eq_one bundle val
    (fun _ => Finset.card_singleton _) (by decide +kernel)
  rwa [show ∑ w ∈ greedyPacking bundle val, val w = 7 by decide +kernel] at h

/-- A single bid, for good `0`. -/
def negBundle (_ : Fin 1) : Finset (Fin 1) := {0}

/-- A negative value for the single bid. -/
def negVal : Fin 1 → ℚ := ![-1]

/-- A single bid of negative value is accepted, and the empty packing is worth more. -/
example : greedyPacking negBundle negVal = {0} ∧
    ∑ w ∈ greedyPacking negBundle negVal, negVal w < ∑ j ∈ (∅ : Finset (Fin 1)), negVal j := by
  decide +kernel

/-- A bid for two goods: the greedy allocation takes it, worth `3/2`, while the two singleton
bids form a packing worth `2`. -/
example : let S : Fin 3 → Finset (Fin 2) := ![{0}, {1}, {0, 1}]
    let v : Fin 3 → ℚ := ![1, 1, 3 / 2]
    greedyPacking S v = {2} ∧ IsPacking S {0, 1} ∧
      ∑ w ∈ greedyPacking S v, v w < ∑ j ∈ ({0, 1} : Finset (Fin 3)), v j := by
  decide +kernel

end CSLibExtTest.Algorithms.Lean.Approximation.GreedySetPackingSingletons
