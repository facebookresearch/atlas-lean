/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Algorithms.Lean.Approximation.GreedySetPacking
public import Mathlib.Data.Fin.VecNotation
import all Mathlib.Data.List.Sort
import Mathlib.Tactic.NormNum

@[expose] public section

/-!
# Tests for greedy weighted set packing

The greedy allocation `greedyPacking` is run on small instances with rational values, by kernel
evaluation (`decide +kernel`); this needs `import all Mathlib.Data.List.Sort`, which exposes
the insertion sort behind `greedyOrder`.

* Two singleton bids against a bid for their union: the union wins when its value exceeds `√2`
  (here `3/2`), which loses value against the two singletons, within the `√2` guarantee; with
  union value `1` the singletons win.
* Four singletons against the union of all four goods, with union value `21/10`: the greedy
  allocation is worth `21/10` against `4`, so no `3/2`-approximation claim for this greedy holds
  on four goods. The ratio `4 / (21/10)` is close to `√4 = 2`.
* Boundary inputs: no bids, pairwise disjoint bundles (all accepted, value zero included), two
  identical bids (the lower index wins the tie) and a single good (the best bid wins).
* A negative value breaks the guarantee, so its nonnegativity hypothesis is needed.
* Ranking by value per good `v / |S|` and by `v / √|S|` differ: on bundles `{0, 1}`, `{0}`, `{1}`
  with values `3, 2, 2` the first ranking accepts the two singletons and the second the pair.
-/

namespace CSLibExtTest.Algorithms.Lean.Approximation.GreedySetPacking

open Cslib.Algorithms.Lean.Approximation.GreedySetPacking

/-! ## Two singletons against their union -/

/-- Bundles of two singleton bids and a bid for their union, over two goods. -/
def pairS : Fin 3 → Finset (Fin 2) := ![{0}, {1}, {0, 1}]

/-- Values `1, 1, u` of the singleton bids and the union bid. -/
def pairV (u : ℚ) : Fin 3 → ℚ := ![1, 1, u]

example : sqrtDensityKey pairS (pairV (3 / 2)) = ![1, 1, 9 / 8] := by decide +kernel

example : greedyOrder (sqrtDensityKey pairS (pairV (3 / 2))) = [2, 0, 1] := by decide +kernel

example : greedyPacking pairS (pairV (3 / 2)) = {2} := by decide +kernel

example : IsPacking pairS {0, 1} := by decide

example : ¬IsPacking pairS {0, 2} := by decide

/-- The union bid blocks both singletons: the greedy allocation is worth `3/2`, the packing of
the two singletons `2`. -/
example : ∑ w ∈ greedyPacking pairS (pairV (3 / 2)), pairV (3 / 2) w = 3 / 2 ∧
    ∑ j ∈ ({0, 1} : Finset (Fin 3)), pairV (3 / 2) j = 2 := by
  decide +kernel

/-- The loss is within the guarantee: `2 ≤ √2 * (3/2)`. -/
example : ∑ j ∈ ({0, 1} : Finset (Fin 3)), (pairV (3 / 2) j : ℝ) ≤
    √(Fintype.card (Fin 2)) * ∑ w ∈ greedyPacking pairS (pairV (3 / 2)), (pairV (3 / 2) w : ℝ) :=
  sum_le_sqrt_card_mul_sum_greedyPacking_rat _ _ (by decide) (by decide +kernel) (by decide)

/-- The singleton bid `0` is charged to the accepted union bid, which meets it. -/
example : ∃ w ∈ greedyPacking pairS (pairV (3 / 2)), ¬Disjoint (pairS w) (pairS 0) ∧
    pairV (3 / 2) 0 ^ 2 * (pairS w).card ≤ pairV (3 / 2) w ^ 2 * (pairS 0).card :=
  exists_charge_greedyPacking _ _ (by decide) 0

/-- With union value `1` the singletons come first and both are accepted. -/
example : greedyPacking pairS (pairV 1) = {0, 1} := by decide +kernel

/-! ## A stronger claim fails on four goods -/

/-- Four singleton bids and a bid for all four goods. -/
def starS : Fin 5 → Finset (Fin 4) := ![{0}, {1}, {2}, {3}, Finset.univ]

/-- Values of the four singletons and of the bid for all goods. -/
def starV : Fin 5 → ℚ := ![1, 1, 1, 1, 21 / 10]

example : greedyPacking starS starV = {4} := by decide +kernel

/-- The squared guarantee on this instance: `4 ^ 2 ≤ 4 * (21/10) ^ 2`. -/
example : (∑ j ∈ ({0, 1, 2, 3} : Finset (Fin 5)), starV j) ^ 2 ≤
    Fintype.card (Fin 4) * (∑ w ∈ greedyPacking starS starV, starV w) ^ 2 :=
  sq_sum_le_card_mul_sq_sum_greedyPacking _ _ (by decide) (by decide +kernel) (by decide)

/-- The greedy allocation is not a `3/2`-approximation on four goods: the four singletons are
worth `4 > 3/2 * 21/10`. In particular it is not optimal. -/
theorem not_threeHalves_approx :
    ¬∀ (n : ℕ) (S : Fin n → Finset (Fin 4)) (v : Fin n → ℚ), (∀ i, (S i).Nonempty) →
      (∀ i, 0 ≤ v i) → ∀ T, IsPacking S T →
        ∑ j ∈ T, v j ≤ 3 / 2 * ∑ w ∈ greedyPacking S v, v w := by
  intro h
  have h4 := h 5 starS starV (by decide) (by decide +kernel) {0, 1, 2, 3} (by decide)
  revert h4
  decide +kernel

/-! ## Boundary inputs -/

-- Outside the nonempty-bundle theorem, division in ℚ gives key zero for an empty bundle.
-- The bundle conflicts with no winner, so the scan still accepts it.
example : let S : Fin 2 → Finset (Fin 1) := ![∅, {0}]
    let v : Fin 2 → ℚ := ![7, 1]
    sqrtDensityKey S v 0 = 0 ∧ greedyPacking S v = {0, 1} := by decide +kernel

/-- With no bids the greedy allocation is empty. -/
example : greedyPacking (![] : Fin 0 → Finset (Fin 1)) (![] : Fin 0 → ℚ) = ∅ := by
  decide +kernel

/-- Three bids with pairwise disjoint bundles, one of value zero. -/
def disjS : Fin 3 → Finset (Fin 3) := ![{0}, {1}, {2}]

/-- Values of the bids with disjoint bundles. -/
def disjV : Fin 3 → ℚ := ![2, 0, 5]

/-- Pairwise disjoint bundles are all accepted, the bid of value zero included. -/
example : greedyPacking disjS disjV = Finset.univ := by decide +kernel

/-- Two identical bids. -/
def tieS : Fin 2 → Finset (Fin 1) := ![{0}, {0}]

/-- Equal values of the two identical bids. -/
def tieV : Fin 2 → ℚ := ![1, 1]

/-- The two identical bids tie; the lower index is scanned first and wins. -/
example : greedyOrder (sqrtDensityKey tieS tieV) = [0, 1] ∧ greedyPacking tieS tieV = {0} := by
  decide +kernel

/-- Three bids for a single good. -/
def oneS : Fin 3 → Finset (Fin 1) := ![{0}, {0}, {0}]

/-- Values of the bids for a single good. -/
def oneV : Fin 3 → ℚ := ![1, 3, 2]

/-- With a single good all bids compete and the most valuable one wins. -/
example : greedyPacking oneS oneV = {1} := by decide +kernel

/-- Values `1, 1, -10`: the negative bid has the largest key. -/
def negV : Fin 3 → ℚ := ![1, 1, -10]

example : greedyPacking pairS negV = {2} := by decide +kernel

/-- With a negative value the conclusion fails: the singletons are worth `2`, more than
`√2 * (-10)`. -/
theorem not_le_sqrt_of_neg :
    ¬∑ j ∈ ({0, 1} : Finset (Fin 3)), (negV j : ℝ) ≤
      √(Fintype.card (Fin 2)) * ∑ w ∈ greedyPacking pairS negV, (negV w : ℝ) := by
  rw [show greedyPacking pairS negV = {2} by decide +kernel]
  norm_num [negV]
  linarith [Real.sqrt_nonneg 2]

/-! ## Value per good against value per square root of size -/

/-- A bid for two goods and two singleton bids. -/
def cardS : Fin 3 → Finset (Fin 2) := ![{0, 1}, {0}, {1}]

/-- Values of the pair bid and the two singleton bids. -/
def cardV : Fin 3 → ℚ := ![3, 2, 2]

/-- The ranking by value per good. -/
def valuePerGood (i : Fin 3) : ℚ := cardV i / (cardS i).card

/-- The pair is ranked last by value per good and first by value per square root of size. -/
example : valuePerGood 0 < valuePerGood 1 ∧ valuePerGood 0 < valuePerGood 2 ∧
    sqrtDensityKey cardS cardV 1 < sqrtDensityKey cardS cardV 0 ∧
    sqrtDensityKey cardS cardV 2 < sqrtDensityKey cardS cardV 0 := by
  decide +kernel

example : greedyPacking cardS cardV = {0} := by decide +kernel

example : greedyBy cardS valuePerGood = {1, 2} := by decide +kernel

/-- Both rankings give packings. -/
example : IsPacking cardS (greedyBy cardS valuePerGood) := isPacking_greedyBy _ _

end CSLibExtTest.Algorithms.Lean.Approximation.GreedySetPacking
