/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import CSLibExt.Complexity.NPComplete.AllOrNothingDefs
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.IntervalCases

namespace MetaMathlibExt.Complexity.NPComplete.AllOrNothing

open MetaMathlibExt.BitstringEncoding (bitDecode bitDecode_bitEncode bitEncode)

/-- The decision problem accepts an encoded instance exactly when it is well formed and feasible. -/
private theorem dec_bitEncode (i : AllOrNothingInstance) :
    allOrNothingDec (bitEncode i) = true ↔ WellFormed i ∧ AllOrNothingFeasible i := by
  simp [allOrNothingDec, bitDecode_bitEncode]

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

/-- A `2 × 2` grid forming one region. -/
private abbrev square : AllOrNothingInstance := (1, [[0, 0], [0, 0]])

/-- A `1 × 1` grid forming one region. -/
private abbrev single : AllOrNothingInstance := (1, [[0]])

/-- Every cell of `square` is in region `0`. -/
private theorem square_region (x : Fin (rows square) × Fin (cols square)) :
    region square x = 0 := by
  obtain ⟨⟨a, ha⟩, ⟨b, hb⟩⟩ := x
  change a < 2 at ha
  change b < 2 at hb
  interval_cases a <;> interval_cases b <;> rfl

/-- The grid of `square` is connected, and so is its one region. -/
private theorem square_wellFormed : WellFormed square := by
  refine ⟨by decide, by decide, by decide, by decide, fun k hk => ?_⟩
  obtain rfl : k = 0 := by change k < 1 at hk; omega
  have hS : {x | region square x = 0} = Set.univ := Set.eq_univ_of_forall square_region
  rw [hS]
  exact (SimpleGraph.induceUnivIso _).symm.connected_iff.1
    ((SimpleGraph.connected_pathGraph_add_one 1).boxProd
      (SimpleGraph.connected_pathGraph_add_one 1))

/-- A `2 × 2` grid of the one region `0` is solved by the unit square: it visits every cell and
never enters the region from outside. -/
private theorem feasible_of_square (R : ℕ) (g : List (List ℕ)) (hr : rows (R, g) = 2)
    (hc : cols (R, g) = 2) (hz : ∀ x, region (R, g) x = 0) : AllOrNothingFeasible (R, g) := by
  obtain ⟨g₀, g₁, rfl⟩ : ∃ g₀ g₁, g = [g₀, g₁] := by
    match g, hr with
    | [g₀, g₁], _ => exact ⟨g₀, g₁, rfl⟩
  obtain ⟨a, b, rfl⟩ : ∃ a b, g₀ = [a, b] := by
    match g₀, hc with
    | [a, b], _ => exact ⟨a, b, rfl⟩
  refine ⟨_, sq 0 0, sq_isCycle 0 0, fun x y _ _ => sq_mem y, fun k hk => ?_,
    fun x y _ h => absurd ((hz x).trans (hz y).symm) h⟩
  rw [List.filter_eq_nil_iff.2 fun d _ => by simp [hz]]
  simp

/-- The unit square solves `square`. -/
private theorem square_feasible : AllOrNothingFeasible square :=
  feasible_of_square _ _ rfl rfl square_region

/-- The one cell of `single` lies on no cycle. -/
private theorem single_not_feasible : ¬ AllOrNothingFeasible single := by
  rintro ⟨u, c, hc, -⟩
  exact no_cycle (fun a b => Prod.ext (fin_one_eq rfl _ _) (fin_one_eq rfl _ _)) c hc

/-- The decision problem accepts the `2 × 2` grid forming one region. -/
example : allOrNothingDec (bitEncode square) = true :=
  (dec_bitEncode _).2 ⟨square_wellFormed, square_feasible⟩

/-- It rejects the `1 × 1` grid, a well-formed instance on which no loop fits. -/
example : WellFormed single ∧ allOrNothingDec (bitEncode single) = false := by
  refine ⟨⟨by decide, by decide, by decide, by decide, fun k hk => ?_⟩, by
    simp [allOrNothingDec, bitDecode_bitEncode, single_not_feasible]⟩
  obtain rfl : k = 0 := by change k < 1 at hk; omega
  have : Nonempty {x : Fin (rows single) × Fin (cols single) | region single x = 0} :=
    ⟨⟨(⟨0, by decide⟩, ⟨0, by decide⟩), rfl⟩⟩
  exact SimpleGraph.Connected.mk fun a b => by
    rw [show a = b from Subtype.ext (Prod.ext (fin_one_eq rfl _ _) (fin_one_eq rfl _ _))]

/-- It rejects a ragged grid: the extra entry of the second row is ignored, so the grid reads as
`square` and the unit square solves it, and only the equal-length check rejects it. -/
example : AllOrNothingFeasible ((1, [[0, 0], [0, 0, 0]]) : AllOrNothingInstance) ∧
    allOrNothingDec (bitEncode ((1, [[0, 0], [0, 0, 0]]) : AllOrNothingInstance)) = false := by
  have hw : ¬ WellFormed ((1, [[0, 0], [0, 0, 0]]) : AllOrNothingInstance) := fun h =>
    absurd (h.2.2.1 [0, 0, 0] (by simp)) (by decide)
  refine ⟨feasible_of_square _ _ rfl rfl fun x => ?_, by
    simp [allOrNothingDec, bitDecode_bitEncode, hw]⟩
  obtain ⟨⟨a, ha⟩, ⟨b, hb⟩⟩ := x
  change a < 2 at ha
  change b < 2 at hb
  interval_cases a <;> interval_cases b <;> rfl

/-- Malformed: the region index `1` is not below the region count `1`. -/
example : ¬ WellFormed ((1, [[0, 1]]) : AllOrNothingInstance) := fun h =>
  absurd (h.2.2.2.1 [0, 1] (by simp) 1 (by simp)) (by decide)

/-- A lone continuation bit is a truncated instance encoding. -/
example : allOrNothingDec [true] = false := by
  have h : bitDecode (α := AllOrNothingInstance) [true] = none := rfl
  simp [allOrNothingDec, h]

end MetaMathlibExt.Complexity.NPComplete.AllOrNothing
