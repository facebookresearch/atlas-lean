/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import CSLibExt.Complexity.NPComplete.UnorderedTreeEditDistanceDefs
import Mathlib.Data.Fin.VecNotation
import Mathlib.Tactic.FinCases

namespace MetaMathlibExt.Complexity.NPComplete.UnorderedTreeEditDistance

open MetaMathlibExt.BitstringEncoding (bitDecode bitDecode_bitEncode bitEncode)

/-- On a decoded instance the decision problem is well-formedness and feasibility. -/
example (i : UnorderedTreeEditDistanceInstance) :
    unorderedTreeEditDistanceDec (bitEncode i) = true ↔
      WellFormed i ∧ UnorderedTreeEditDistanceFeasible i := by
  simp [unorderedTreeEditDistanceDec, bitDecode_bitEncode]

/-- `ofList` reads a parent code `0` as a root and `k + 1` as parent `k`; labels come along. -/
example : (ofList [(0, 5), (1, 7)]).parent ⟨1, by decide⟩ = some ⟨0, by decide⟩ ∧
    (ofList [(0, 5), (1, 7)]).parent ⟨0, by decide⟩ = none ∧
    (ofList [(0, 5), (1, 7)]).label ⟨1, by decide⟩ = 7 := by decide

/-- A parent code past the end of the list also reads as a root. -/
example : (ofList [(5, 0)]).parent ⟨0, by decide⟩ = none := by decide

/-- A forest is isomorphic to itself. -/
private theorem iso_refl (F : LabeledForest) : Iso F F :=
  ⟨Equiv.refl _, fun x => by simp, fun _ => rfl⟩

/-- When every parent comes before its child, the forest is acyclic. -/
private theorem acyclic_of_lt (F : LabeledForest) (h : ∀ a b, F.parent a = some b → b < a) :
    F.Acyclic := by
  intro x hx
  have key : ∀ a b, Relation.TransGen (fun a b => F.parent a = some b) a b → b < a := by
    intro a b hab
    induction hab with
    | single h' => exact h _ _ h'
    | tail _ h' ih => exact (h _ _ h').trans ih
  exact lt_irrefl x (key x x hx)

/-- The one-node tree with label `c`. -/
private abbrev node (c : ℕ) : List (ℕ × ℕ) := [(0, c)]

/-- Any two nodes of a one-node list are equal. -/
private theorem one_node {l : List (ℕ × ℕ)} (hl : l.length = 1) (x y : Fin (ofList l).n) :
    x = y :=
  Fin.ext (by
    have hx := x.isLt
    have hy := y.isLt
    change (x : ℕ) < l.length at hx
    change (y : ℕ) < l.length at hy
    omega)

/-- The one-node tree is a tree. -/
private theorem node_isTree (c : ℕ) : (ofList (node c)).IsTree :=
  ⟨acyclic_of_lt _ fun a b h => by simp [ofList, node] at h,
    ⟨⟨0, Nat.one_pos⟩, by simp [ofList, node], fun r _ => one_node rfl _ _⟩⟩

/-- Identical one-node trees need no edit: accepted with `K = 0`. -/
example :
    unorderedTreeEditDistanceDec (bitEncode ((node 5, node 5,
        0) : UnorderedTreeEditDistanceInstance)) = true := by
  have hw : WellFormed ((node 5, node 5, 0) : UnorderedTreeEditDistanceInstance) :=
    ⟨by decide, by decide, node_isTree 5, node_isTree 5⟩
  have hf : UnorderedTreeEditDistanceFeasible ((node 5, node 5,
      0) : UnorderedTreeEditDistanceInstance) :=
    ⟨0, le_rfl, fun _ => ofList (node 5), rfl, iso_refl _, fun _ => (node_isTree 5).1,
      fun j => j.elim0⟩
  simp [unorderedTreeEditDistanceDec, bitDecode_bitEncode, hw, hf]

/-- One-node trees with labels `5` and `6` differ, so they are not isomorphic. -/
private theorem node_not_iso : ¬ Iso (ofList (node 5)) (ofList (node 6)) := by
  rintro ⟨e, -, hl⟩
  have := hl ⟨0, by decide⟩
  rw [one_node rfl (e ⟨0, by decide⟩) ⟨0, by decide⟩] at this
  exact absurd this (by decide)

/-- Without edits the labels `5` and `6` cannot be matched: the well-formed `K = 0` is
rejected. -/
example : WellFormed ((node 5, node 6, 0) : UnorderedTreeEditDistanceInstance) ∧
    unorderedTreeEditDistanceDec (bitEncode ((node 5, node 6,
        0) : UnorderedTreeEditDistanceInstance)) = false := by
  have h : ¬ UnorderedTreeEditDistanceFeasible ((node 5, node 6,
      0) : UnorderedTreeEditDistanceInstance) := by
    rintro ⟨k, hk, P, h0, hlast, -, -⟩
    obtain rfl : k = 0 := Nat.le_zero.mp hk
    exact node_not_iso (h0 ▸ hlast)
  exact ⟨⟨by decide, by decide, node_isTree 5, node_isTree 6⟩,
    by simp [unorderedTreeEditDistanceDec, bitDecode_bitEncode, h]⟩

/-- Relabelling the only node turns label `5` into `6`. -/
private theorem relabel_step : Relabels (ofList (node 5)) (ofList (node 6)) :=
  ⟨Equiv.refl _, ⟨0, Nat.one_pos⟩, fun x => by simp [ofList, node],
    fun x hx => absurd (one_node (l := node 6) rfl x ⟨0, Nat.one_pos⟩) hx⟩

/-- One relabelling turns label `5` into `6`: feasible with `K = 1`. -/
example :
    UnorderedTreeEditDistanceFeasible ((node 5, node 6,
        1) : UnorderedTreeEditDistanceInstance) := by
  refine ⟨1, le_rfl, ![ofList (node 5), ofList (node 6)], rfl, iso_refl _, fun j => ?_,
    fun j => by fin_cases j; exact Or.inl relabel_step⟩
  fin_cases j
  · exact (node_isTree 5).1
  · exact (node_isTree 6).1

/-- Deleting the leaf `1` of the two-node tree `5 - 7` leaves the one-node tree `5`: the
surviving node keeps its label and its (empty) parent. -/
example : Deletes (ofList [(0, 5), (1, 7)]) (ofList (node 5)) := by
  refine ⟨⟨1, by decide⟩, fun _ => ⟨0, by decide⟩, fun a b _ => one_node rfl a b,
    fun _ h => absurd (congrArg Fin.val h) (show (0 : ℕ) ≠ 1 by decide), fun y hy => ⟨⟨0,
        by decide⟩, ?_⟩,
    fun x => ?_, fun x => ?_⟩
  · revert hy
    revert y
    decide
  · rw [one_node rfl x ⟨0, by decide⟩]
    decide
  · rw [one_node rfl x ⟨0, by decide⟩]
    decide

/-- Parent codes may not exceed the list length: a code `5` in a one-node list is malformed,
although it reads as a root and the tree matches itself. -/
example :
    UnorderedTreeEditDistanceFeasible (([(5, 0)], [(5, 0)],
        0) : UnorderedTreeEditDistanceInstance) ∧
    ¬ WellFormed (([(5, 0)], [(5, 0)], 0) : UnorderedTreeEditDistanceInstance) :=
  ⟨⟨0, le_rfl, fun _ => ofList [(5, 0)], rfl, iso_refl _,
      fun _ => acyclic_of_lt _ fun a b h => by
        rw [one_node (l := [(5, 0)]) rfl a ⟨0, Nat.one_pos⟩] at h
        simp [ofList] at h,
      fun j => j.elim0⟩,
    fun h => absurd (h.1 _ (List.mem_singleton_self _)) (by decide)⟩

/-- A tree has a single root: two roots make a forest, which is malformed. -/
example : ¬ WellFormed (([(0, 1), (0, 2)], node 1, 1) : UnorderedTreeEditDistanceInstance) := by
  rintro ⟨-, -, ⟨-, r, -, huniq⟩, -⟩
  have h0 := huniq ⟨0, by decide⟩ (by decide)
  have h1 := huniq ⟨1, by decide⟩ (by decide)
  exact absurd (h0.trans h1.symm) (by decide)

/-- A lone continuation bit decodes to no instance and is rejected. -/
example : unorderedTreeEditDistanceDec [true] = false := by
  have h : bitDecode (α := UnorderedTreeEditDistanceInstance) [true] = none := rfl
  simp [unorderedTreeEditDistanceDec, h]

end MetaMathlibExt.Complexity.NPComplete.UnorderedTreeEditDistance
