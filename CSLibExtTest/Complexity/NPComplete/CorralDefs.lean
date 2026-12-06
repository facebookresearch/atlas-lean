/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import CSLibExt.Complexity.NPComplete.CorralDefs
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.IntervalCases

namespace MetaMathlibExt.Complexity.NPComplete.Corral

open MetaMathlibExt.BitstringEncoding (bitDecode bitDecode_bitEncode bitEncode)

/-- The decision problem accepts an encoded instance exactly when it is well formed and feasible. -/
private theorem dec_bitEncode (i : CorralInstance) :
    corralDec (bitEncode i) = true ↔ WellFormed i ∧ CorralFeasible i := by
  simp [corralDec, bitDecode_bitEncode]

/-- The unit square `(0, 0), (0, 1), (1, 1), (1, 0)` as a closed walk in a grid with at least two
rows and two columns. -/
private def sq (a b : ℕ) :
    (SimpleGraph.pathGraph (a + 2) □ SimpleGraph.pathGraph (b + 2)).Walk (0, 0) (0, 0) :=
  .cons (v := (0, 1)) (by simp [SimpleGraph.boxProd_adj, SimpleGraph.pathGraph_adj])
    (.cons (v := (1, 1)) (by simp [SimpleGraph.boxProd_adj, SimpleGraph.pathGraph_adj])
      (.cons (v := (1, 0)) (by simp [SimpleGraph.boxProd_adj, SimpleGraph.pathGraph_adj])
        (.cons (by simp [SimpleGraph.boxProd_adj, SimpleGraph.pathGraph_adj]) .nil)))

/-- The unit square is a cycle. -/
private theorem sq_isCycle (a b : ℕ) : (sq a b).IsCycle := by
  simp [sq, SimpleGraph.Walk.cons_isCycle_iff, SimpleGraph.Walk.cons_isPath_iff, Prod.ext_iff]

/-- In a `2 × 2` grid the unit square visits every cell. -/
private theorem sq_mem (x : Fin 2 × Fin 2) : x ∈ (sq 0 0).support := by
  fin_cases x <;> simp [sq]

/-- Two elements of `Fin n` are equal when `n = 1`. -/
private theorem fin_one_eq {n : ℕ} (h : n = 1) (a b : Fin n) : a = b :=
  Fin.ext (by have := a.isLt; have := b.isLt; omega)

/-- A graph on a type with one element has no cycle. -/
private theorem no_cycle {α : Type*} {G : SimpleGraph α} (h : ∀ a b : α, a = b) {u : α}
    (c : G.Walk u u) : ¬ c.IsCycle := by
  intro hc
  cases c with
  | nil => exact SimpleGraph.Walk.not_isCycle_nil hc
  | cons hadj _ => exact G.ne_of_adj hadj (h _ _)

/-- The `1 × 1` grid whose square holds `1`. -/
private abbrev one : CorralInstance := [[1]]

/-- The `1 × 1` grid whose square holds `2`. -/
private abbrev two : CorralInstance := [[2]]

/-- In a `1 × 1` grid a square sees only itself. -/
private theorem visible_one (i : CorralInstance) (hr : rows i = 1) (hc : cols i = 1)
    {u : Fin (rows i + 1) × Fin (cols i + 1)} (l : (Lines i).Walk u u) : visible i l 0 0 = 1 := by
  simp [visible, hr, hc]

/-- The loop around the one square of `one` has it inside and seeing one square. -/
private theorem one_feasible : CorralFeasible one := by
  refine ⟨_, sq 0 0, sq_isCycle 0 0, fun r hr c hc _ => ?_⟩
  obtain rfl : r = 0 := by change r < 1 at hr; omega
  obtain rfl : c = 0 := by change c < 1 at hc; omega
  exact ⟨by unfold Inside; decide, visible_one one rfl rfl _⟩

/-- The square of `two` sees one square whatever the loop, not two. -/
private theorem two_not_feasible : ¬ CorralFeasible two := by
  rintro ⟨u, l, -, h⟩
  have := (h 0 (by decide) 0 (by decide) (by decide)).2
  rw [visible_one two rfl rfl] at this
  exact absurd this (by decide)

/-- The decision problem accepts the `1 × 1` grid holding `1`. -/
example : corralDec (bitEncode one) = true :=
  (dec_bitEncode _).2 ⟨by unfold WellFormed; decide, one_feasible⟩

/-- It rejects the `1 × 1` grid holding `2`, a well-formed instance. -/
example : WellFormed two ∧ corralDec (bitEncode two) = false :=
  ⟨by unfold WellFormed; decide, by simp [corralDec, bitDecode_bitEncode, two_not_feasible]⟩

/-- It rejects a ragged grid: the empty second row reads as an empty square, the loop around the
first square solves it, and only the equal-length check rejects it. -/
example : CorralFeasible ([[1], []] : CorralInstance) ∧
    corralDec (bitEncode ([[1], []] : CorralInstance)) = false := by
  have hw : ¬ WellFormed ([[1], []] : CorralInstance) := by unfold WellFormed; decide
  refine ⟨⟨_, sq 1 0, sq_isCycle 1 0, fun r hr c hc hpos => ?_⟩, by
    simp [corralDec, bitDecode_bitEncode, hw]⟩
  change r < 2 at hr
  change c < 1 at hc
  obtain rfl : c = 0 := by omega
  interval_cases r
  · exact ⟨by unfold Inside; decide, by decide⟩
  · exact absurd hpos (by decide)

/-- A lone continuation bit is a truncated instance encoding. -/
example : corralDec [true] = false := by
  have h : bitDecode (α := CorralInstance) [true] = none := rfl
  simp [corralDec, h]

end MetaMathlibExt.Complexity.NPComplete.Corral
