/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import CSLibExt.Complexity.NPComplete.DecisionTreeThreePositivesDefs

namespace MetaMathlibExt.Complexity.NPComplete.DecisionTreeThreePositives

open DecisionTree (DecisionTreeInstance DecisionTreeFeasible Tree Identifies externalPathLength)
open MetaMathlibExt.BitstringEncoding (bitDecode bitDecode_bitEncode bitEncode)

/-- On a decoded instance the decision problem is well-formedness and feasibility. -/
example (i : DecisionTreeInstance) :
    decisionTreeThreePositivesDec (bitEncode i) = true ↔
      WellFormed i ∧ DecisionTreeFeasible i := by
  simp [decisionTreeThreePositivesDec, bitDecode_bitEncode]

/-- Two objects separated by the one test `[false, true]`; bound `K`. -/
private abbrev twoObjects (K : ℕ) : DecisionTreeInstance := (2, [[false, true]], K)

/-- A root at depth `d` puts every leaf at depth `d` or more. -/
private theorem le_externalPathLength (d : ℕ) (t : Tree) : d ≤ externalPathLength d t := by
  induction t generalizing d with
  | leaf => exact le_rfl
  | node _ z o ihz _ =>
    exact (Nat.le_succ d).trans ((ihz (d + 1)).trans (Nat.le_add_right _ _))

/-- The two objects are well formed for a positive bound: the test has one positive. -/
private theorem twoObjects_wellFormed (K : ℕ) (hK : 0 < K) : WellFormed (twoObjects K) :=
  ⟨⟨by dsimp only; decide, hK⟩, by dsimp only; decide⟩

/-- The decision problem accepts the two objects with bound `2`. -/
example : decisionTreeThreePositivesDec (bitEncode (twoObjects 2)) = true := by
  have hf : DecisionTreeFeasible (twoObjects 2) :=
    ⟨.node 0 (.leaf 0) (.leaf 1), by simp only [Identifies]; decide, by decide⟩
  simp [decisionTreeThreePositivesDec, bitDecode_bitEncode, twoObjects_wellFormed 2 (by decide),
    hf]

/-- It rejects the well-formed bound `1`: a tree with a test has two leaves at depth `1` or
more, and a leaf identifies one object only. -/
example : WellFormed (twoObjects 1) ∧
    decisionTreeThreePositivesDec (bitEncode (twoObjects 1)) = false := by
  have hf : ¬ DecisionTreeFeasible (twoObjects 1) := by
    rintro ⟨tr, hid, hK⟩
    cases tr with
    | leaf x =>
      simp only [Identifies] at hid
      have h0 : 0 ∈ ({x} : Finset ℕ) := hid ▸ by decide
      have h1 : 1 ∈ ({x} : Finset ℕ) := hid ▸ by decide
      simp at h0 h1
      omega
    | node t z o =>
      have a := le_externalPathLength 1 z
      have b := le_externalPathLength 1 o
      change externalPathLength 1 z + externalPathLength 1 o ≤ 1 at hK
      omega
  exact ⟨twoObjects_wellFormed 1 (by decide),
    by simp [decisionTreeThreePositivesDec, bitDecode_bitEncode, hf]⟩

/-- Four objects, an all-positive test `0` and two tests that split them in halves. -/
private abbrev fourObjects : DecisionTreeInstance :=
  (4, [[true, true, true, true], [false, true, false, true], [false, false, true, true]], 8)

/-- Malformed but feasible: test `0` is positive on four objects, though the tree never uses it;
tests `1` and `2` identify the objects at total depth `8`. The parent DECISION TREE instance is
well formed, and only the bound on positives rejects it. -/
example : DecisionTree.WellFormed fourObjects ∧ DecisionTreeFeasible fourObjects ∧
    ¬ WellFormed fourObjects ∧
    decisionTreeThreePositivesDec (bitEncode fourObjects) = false := by
  have hw : ¬ WellFormed fourObjects :=
    fun h => absurd (h.2 [true, true, true, true] (by simp)) (by decide)
  refine ⟨⟨by decide, by decide⟩,
    ⟨.node 1 (.node 2 (.leaf 0) (.leaf 2)) (.node 2 (.leaf 1) (.leaf 3)),
      by simp only [Identifies]; decide, by decide⟩, hw,
    by simp [decisionTreeThreePositivesDec, bitDecode_bitEncode, hw]⟩

/-- A lone continuation bit decodes to no instance and is rejected. -/
example : decisionTreeThreePositivesDec [true] = false := by
  have h : bitDecode (α := DecisionTreeInstance) [true] = none := rfl
  simp [decisionTreeThreePositivesDec, h]

end MetaMathlibExt.Complexity.NPComplete.DecisionTreeThreePositives
