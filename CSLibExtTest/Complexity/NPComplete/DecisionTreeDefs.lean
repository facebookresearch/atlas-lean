/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import CSLibExt.Complexity.NPComplete.DecisionTreeDefs

namespace MetaMathlibExt.Complexity.NPComplete.DecisionTree

open MetaMathlibExt.BitstringEncoding (bitDecode bitDecode_bitEncode bitEncode)

/-- On a decoded instance the decision problem is well-formedness and feasibility. -/
example (i : DecisionTreeInstance) :
    decisionTreeDec (bitEncode i) = true ↔ WellFormed i ∧ DecisionTreeFeasible i := by
  simp [decisionTreeDec, bitDecode_bitEncode]

/-- Two objects separated by the one test `[false, true]`; bound `K`. -/
private abbrev twoObjects (K : ℕ) : DecisionTreeInstance := (2, [[false, true]], K)

/-- The tree that asks the one test and answers by its outcome. -/
private abbrev split : Tree := .node 0 (.leaf 0) (.leaf 1)

/-- `test` reads a test's outcome, `false` when the entry is missing; `externalPathLength` sums
the leaf depths. -/
example : test (twoObjects 2) 0 1 = true ∧ test (twoObjects 2) 0 0 = false ∧
    test (twoObjects 2) 3 0 = false ∧ externalPathLength 0 split = 2 ∧
    externalPathLength 0 (.node 0 split (.leaf 2)) = 5 := by
  decide

/-- The split tree identifies both objects. -/
private theorem split_identifies : Identifies (twoObjects 2) (Finset.range 2) split := by
  simp only [Identifies]
  exact ⟨by decide, by decide, by decide⟩

/-- A tree may only use listed tests: asking test `1` of a one-test instance fails. -/
example : ¬ Identifies (twoObjects 2) (Finset.range 2) (.node 1 (.leaf 0) (.leaf 1)) := by
  simp only [Identifies]
  decide

/-- A leaf names one object, so a single leaf cannot identify two. -/
example : ¬ Identifies (twoObjects 2) (Finset.range 2) (.leaf 0) := by
  simp only [Identifies]
  decide

/-- A root at depth `d` puts every leaf at depth `d` or more. -/
private theorem le_externalPathLength (d : ℕ) (t : Tree) : d ≤ externalPathLength d t := by
  induction t generalizing d with
  | leaf => exact le_rfl
  | node _ z o ihz _ =>
    exact (Nat.le_succ d).trans ((ihz (d + 1)).trans (Nat.le_add_right _ _))

/-- The decision problem accepts the two objects with bound `2`. -/
example : decisionTreeDec (bitEncode (twoObjects 2)) = true := by
  have hw : WellFormed (twoObjects 2) := ⟨by decide, by decide⟩
  have hf : DecisionTreeFeasible (twoObjects 2) := ⟨split, split_identifies, by decide⟩
  simp [decisionTreeDec, bitDecode_bitEncode, hw, hf]

/-- It rejects the bound `1`: a leaf identifies one object only, and a tree with a test has two
leaves at depth `1` or more. -/
example : WellFormed (twoObjects 1) ∧ decisionTreeDec (bitEncode (twoObjects 1)) = false := by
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
  exact ⟨⟨by decide, by decide⟩, by simp [decisionTreeDec, bitDecode_bitEncode, hf]⟩

/-- Malformed but feasible: one object needs no test, so the leaf meets the bound `0`, which
is not positive; the decision problem rejects the instance only through `WellFormed`. -/
example : DecisionTreeFeasible (1, [], 0) ∧
    decisionTreeDec (bitEncode ((1, [], 0) : DecisionTreeInstance)) = false := by
  have hw : ¬ WellFormed ((1, [], 0) : DecisionTreeInstance) :=
    fun h => absurd h.2 (by decide)
  exact ⟨⟨.leaf 0, by simp only [Identifies]; decide, le_rfl⟩,
    by simp [decisionTreeDec, bitDecode_bitEncode, hw]⟩

/-- Malformed: a test of the wrong length. -/
example : ¬ WellFormed ((2, [[true]], 2) : DecisionTreeInstance) := by
  unfold WellFormed; decide

/-- A lone continuation bit decodes to no instance and is rejected. -/
example : decisionTreeDec [true] = false := by
  have h : bitDecode (α := DecisionTreeInstance) [true] = none := rfl
  simp [decisionTreeDec, h]

end MetaMathlibExt.Complexity.NPComplete.DecisionTree
