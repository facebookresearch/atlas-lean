/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import CSLibExt.Complexity.NPComplete.CountryRoadDefs
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.IntervalCases

namespace MetaMathlibExt.Complexity.NPComplete.CountryRoad

open MetaMathlibExt.BitstringEncoding (bitDecode bitDecode_bitEncode bitEncode)

/-- The decision problem accepts an encoded instance exactly when it is well formed and feasible. -/
private theorem dec_bitEncode (i : CountryRoadInstance) :
    countryRoadDec (bitEncode i) = true ↔ WellFormed i ∧ CountryRoadFeasible i := by
  simp [countryRoadDec, bitDecode_bitEncode]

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

/-- A `2 × 2` grid forming one region, numbered `4` (entry `5`). -/
private abbrev square : CountryRoadInstance := ([[0, 0], [0, 0]], [5])

/-- A `1 × 1` grid forming one region without a number. -/
private abbrev single : CountryRoadInstance := ([[0]], [0])

/-- A `2 × 2` grid of the one region `0`, numbered `4`, is solved by the unit square: it meets the
region, never enters it from outside, and passes through its four cells. -/
private theorem feasible_of_square (g : List (List ℕ)) (hr : rows (g, [5]) = 2)
    (hc : cols (g, [5]) = 2) (hz : ∀ x, region (g, [5]) x = 0) :
    CountryRoadFeasible (g, [5]) := by
  obtain ⟨g₀, g₁, rfl⟩ : ∃ g₀ g₁, g = [g₀, g₁] := by
    match g, hr with
    | [g₀, g₁], _ => exact ⟨g₀, g₁, rfl⟩
  obtain ⟨a, b, rfl⟩ : ∃ a b, g₀ = [a, b] := by
    match g₀, hc with
    | [a, b], _ => exact ⟨a, b, rfl⟩
  refine ⟨_, sq 0 0, sq_isCycle 0 0, ⟨fun k hk => ⟨(⟨0, by omega⟩, ⟨0, by omega⟩), sq_mem _, ?_⟩,
    fun k hk => ?_,
    fun k hk _ => ?_, fun x y _ h => absurd ((hz x).trans (hz y).symm) h⟩⟩
  · obtain rfl : k = 0 := by change k < 1 at hk; omega
    exact hz _
  · rw [List.filter_eq_nil_iff.2 fun d _ => by simp [hz]]
    simp
  · obtain rfl : k = 0 := by change k < 1 at hk; omega
    rw [Finset.filter_true_of_mem fun x _ => ⟨hz x, sq_mem x⟩]
    rfl

/-- Every cell of `square` is in region `0`. -/
private theorem square_region (x : Cell square) : region square x = 0 := by
  obtain ⟨⟨a, ha⟩, ⟨b, hb⟩⟩ := x
  change a < 2 at ha
  change b < 2 at hb
  interval_cases a <;> interval_cases b <;> rfl

/-- The decision problem accepts the `2 × 2` grid forming one region numbered `4`. -/
example : countryRoadDec (bitEncode square) = true := by
  refine (dec_bitEncode _).2 ⟨⟨by decide, by decide, by decide, by decide, fun k hk => ?_⟩,
    feasible_of_square _ rfl rfl square_region⟩
  obtain rfl : k = 0 := by change k < 1 at hk; omega
  have hS : {x | region square x = 0} = Set.univ := Set.eq_univ_of_forall square_region
  rw [hS]
  exact (SimpleGraph.induceUnivIso _).symm.connected_iff.1
    ((SimpleGraph.connected_pathGraph_add_one 1).boxProd
      (SimpleGraph.connected_pathGraph_add_one 1))

/-- It rejects the `1 × 1` grid, a well-formed instance on which no loop fits. -/
example : WellFormed single ∧ countryRoadDec (bitEncode single) = false := by
  have hinf : ¬ CountryRoadFeasible single := fun ⟨_, c, hc, _⟩ =>
    no_cycle (fun a b => Prod.ext (fin_one_eq rfl _ _) (fin_one_eq rfl _ _)) c hc
  refine ⟨⟨by decide, by decide, by decide, by decide, fun k hk => ?_⟩, by
    simp [countryRoadDec, bitDecode_bitEncode, hinf]⟩
  obtain rfl : k = 0 := by change k < 1 at hk; omega
  have : Nonempty {x : Cell single | region single x = 0} :=
    ⟨⟨(⟨0, by decide⟩, ⟨0, by decide⟩), rfl⟩⟩
  exact SimpleGraph.Connected.mk fun a b => by
    rw [show a = b from Subtype.ext (Prod.ext (fin_one_eq rfl _ _) (fin_one_eq rfl _ _))]

/-- It rejects a ragged grid: the extra entry of the second row is ignored, so the unit square
solves it, and only the equal-length check rejects it. -/
example : CountryRoadFeasible ([[0, 0], [0, 0, 0]], [5]) ∧
    countryRoadDec (bitEncode (([[0, 0], [0, 0, 0]], [5]) : CountryRoadInstance)) = false := by
  have hw : ¬ WellFormed (([[0, 0], [0, 0, 0]], [5]) : CountryRoadInstance) := fun h =>
    absurd (h.2.2.1 [0, 0, 0] (by simp)) (by decide)
  refine ⟨feasible_of_square _ rfl rfl fun x => ?_, by
    simp [countryRoadDec, bitDecode_bitEncode, hw]⟩
  obtain ⟨⟨a, ha⟩, ⟨b, hb⟩⟩ := x
  change a < 2 at ha
  change b < 2 at hb
  interval_cases a <;> interval_cases b <;> rfl

/-- Malformed: the region index `1` is not below the region count `1`. -/
example : ¬ WellFormed (([[0, 1]], [0]) : CountryRoadInstance) := fun h =>
  absurd (h.2.2.2.1 [0, 1] (by simp) 1 (by simp)) (by decide)

/-- A lone continuation bit is a truncated instance encoding. -/
example : countryRoadDec [true] = false := by
  have h : bitDecode (α := CountryRoadInstance) [true] = none := rfl
  simp [countryRoadDec, h]

end MetaMathlibExt.Complexity.NPComplete.CountryRoad
