/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import MathlibExt.GameTheory.FairDivision.FractionalParetoProp1
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum.Basic

/-!
# Tests for fractional Pareto optimality and weighted PROP1

* Two agents and two items, item `o` a good for agent `o` and a chore for the other agent:
  giving each agent its good is fractionally Pareto optimal.
* One agent and one chore worth `-1`: giving it the chore is fractionally Pareto optimal, since a
  fractional allocation allocates all of every item, so no part of the chore can be left out.
* Two goods worth `2` and `3` to agent `0` and `1` and `2` to agent `1`: giving good `0` to
  agent `1` and good `1` to agent `0` is Pareto optimal but not fractionally Pareto optimal.
  Giving good `0` to agent `0` and splitting good `1` equally raises agent `0` from `3` to
  `7 / 2` and keeps agent `1` at `1`.
* Two items worth `4` each to agent `0`, and `0` and `-1` to agent `1`: giving both to agent
  `1` is weighted PROP1 for equal entitlements but not for entitlements `2 / 3` and `1 / 3`.
  Giving item `o` to agent `o` is weighted PROP1 for equal entitlements, agent `1` only after
  removing its chore.
-/

set_option autoImplicit false

namespace MathlibExtTest.GameTheory.FairDivision.FractionalParetoProp1

open MathlibExt.GameTheory.FairDivision.Indivisible

/-- The value of a complete allocation of two items, item by item. -/
private theorem value_fin_two (v : Fin 2 → Fin 2 → ℝ) (B : Fin 2 → Fin 2) (i : Fin 2) :
    value v B i = (if B 0 = i then v i 0 else 0) + (if B 1 = i then v i 1 else 0) := by
  simp [value, bundleValue, bundle, Finset.sum_filter, Fin.sum_univ_two]

/-- Item `o` goes to agent `o`. -/
private def diagonal (o : Fin 2) : Fin 2 := o

/-! ### A fractionally Pareto optimal allocation of mixed items -/

/-- Item `o` is worth `1` to agent `o` and `-1` to the other agent. -/
private def mixedValues (i o : Fin 2) : ℝ := if i = o then 1 else -1

/-- Each agent receives its good and none of its chores, the most that any fractional
allocation gives it. -/
example : IsFractionallyParetoOptimal mixedValues diagonal := by
  rintro ⟨x, -, i, hi⟩
  rw [value_fin_two] at hi
  have h00 := (x 0).weights_apply_le_one 0
  have h11 := (x 1).weights_apply_le_one 1
  have h01 := (x 0).weights_nonneg 1
  have h10 := (x 1).weights_nonneg 0
  fin_cases i <;> simp [diagonal, mixedValues, Fin.sum_univ_two] at hi <;> linarith

/-! ### Every item is allocated fully -/

/-- The single item is worth `-1` to the single agent. -/
private def choreValue (_ : Fin 1) (_ : Fin 1) : ℝ := -1

/-- Every fractional allocation gives the single agent all of the chore, worth `-1`, which is
its value for keeping the chore. -/
example : IsFractionallyParetoOptimal choreValue (fun _ => 0) := by
  rintro ⟨x, -, i, hi⟩
  fin_cases i
  simp [value, bundleValue, bundle, choreValue] at hi

/-! ### Pareto optimal but not fractionally Pareto optimal -/

/-- Goods `0` and `1` are worth `2` and `3` to agent `0`, and `1` and `2` to agent `1`. -/
private def goodValues : Fin 2 → Fin 2 → ℝ := ![![2, 3], ![1, 2]]

/-- Good `0` goes to agent `1` and good `1` to agent `0`. -/
private def swapped : Fin 2 → Fin 2 := ![1, 0]

/-- No complete allocation improves the values `3` and `1` of the two agents. -/
example : IsParetoOptimal goodValues swapped := by
  rintro ⟨B, hle, i, hlt⟩
  have h0 := hle 0
  have h1 := hle 1
  simp only [value_fin_two] at h0 h1 hlt
  generalize hb0 : B 0 = b0 at h0 h1 hlt
  generalize hb1 : B 1 = b1 at h0 h1 hlt
  revert h0 h1 hlt
  fin_cases b0 <;> fin_cases b1 <;> fin_cases i <;> norm_num [swapped, goodValues]

/-- Giving good `0` to agent `0` and good `1` half to each agent improves agent `0`. -/
example : ¬ IsFractionallyParetoOptimal goodValues swapped := by
  intro h
  refine h ⟨![.single 0, .duple 0 1 (s := 1 / 2) (t := 1 / 2) (by norm_num) (by norm_num)
    (by norm_num)], fun j => ?_, 0, ?_⟩
  · fin_cases j <;> norm_num [value_fin_two, swapped, goodValues, Fin.sum_univ_two,
      Finsupp.single_apply]
  · norm_num [value_fin_two, swapped, goodValues, Fin.sum_univ_two, Finsupp.single_apply]

/-! ### Weighted PROP1 -/

/-- Both items are worth `4` to agent `0`; item `0` is worth `0` and item `1` is worth `-1` to
agent `1`. -/
private def pairValues : Fin 2 → Fin 2 → ℝ := ![![4, 4], ![0, -1]]

/-- Both items go to agent `1`. -/
private def toOne (_ : Fin 2) : Fin 2 := 1

/-- Equal entitlements `1 / 2`. -/
private noncomputable def equalShares (_ : Fin 2) : ℝ := 1 / 2

/-- Entitlements `2 / 3` for agent `0` and `1 / 3` for agent `1`. -/
private noncomputable def unequalShares : Fin 2 → ℝ := ![2 / 3, 1 / 3]

private theorem bundle_toOne_zero : bundle toOne 0 = ∅ := by decide

private theorem bundle_toOne_one : bundle toOne 1 = Finset.univ := by decide

private theorem bundle_diagonal_one : bundle diagonal 1 = {1} := by decide

/-- Agent `0` reaches its share `4` by adding either item. Agent `1`, with value `-1` below its
share `-1 / 2`, reaches it by removing item `1`. -/
example : IsWeightedPROP1 pairValues equalShares toOne := by
  intro i
  fin_cases i
  · refine Or.inr (Or.inl ⟨0, by simp [bundle_toOne_zero], ?_⟩)
    norm_num [value_fin_two, bundleValue, toOne, pairValues, equalShares, Fin.sum_univ_two]
  · refine Or.inr (Or.inr ⟨1, by simp [bundle_toOne_one], ?_⟩)
    norm_num [value_fin_two, bundleValue, toOne, pairValues, equalShares, Fin.sum_univ_two]

/-- With entitlement `2 / 3`, agent `0`'s share `16 / 3` exceeds the value `4` of either item,
and its bundle is empty. -/
example : ¬ IsWeightedPROP1 pairValues unequalShares toOne := by
  intro h
  rcases h 0 with h | ⟨o, -, h⟩ | ⟨o, ho, -⟩
  · norm_num [value_fin_two, bundleValue, toOne, pairValues, unequalShares,
      Fin.sum_univ_two] at h
  · fin_cases o <;> norm_num [value_fin_two, bundleValue, toOne, pairValues, unequalShares,
      Fin.sum_univ_two] at h
  · simp [bundle_toOne_zero] at ho

/-- Agent `0` keeps item `0`, worth its share `4`. Agent `1` keeps the chore, worth `-1`, below
its share `-1 / 2`, and reaches the share after removing it. -/
example : IsWeightedPROP1 pairValues equalShares diagonal := by
  intro i
  fin_cases i
  · refine Or.inl ?_
    norm_num [value_fin_two, bundleValue, diagonal, pairValues, equalShares, Fin.sum_univ_two]
  · refine Or.inr (Or.inr ⟨1, by simp [bundle_diagonal_one], ?_⟩)
    norm_num [value_fin_two, bundleValue, diagonal, pairValues, equalShares, Fin.sum_univ_two]

/-- Agent `1` reaches its share neither with its bundle nor after adding item `0`, the only
item outside its bundle. -/
example : ¬ equalShares 1 * bundleValue pairValues 1 Finset.univ ≤ value pairValues diagonal 1 ∧
    ¬ equalShares 1 * bundleValue pairValues 1 Finset.univ ≤
      value pairValues diagonal 1 + pairValues 1 0 := by
  norm_num [value_fin_two, bundleValue, diagonal, pairValues, equalShares, Fin.sum_univ_two]

end MathlibExtTest.GameTheory.FairDivision.FractionalParetoProp1
