/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import CSLibExt.Complexity.NPComplete.MinBisectionUnitDiskGraphsDefs
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.IntervalCases

namespace MetaMathlibExt.Complexity.NPComplete.MinBisectionUnitDiskGraphs

open MetaMathlibExt.BitstringEncoding (bitDecode bitDecode_bitEncode bitEncode)
open MetaMathlibExt.Complexity.NPComplete.MaxCutUnitDiskGraphs
open MetaMathlibExt.Complexity.NPComplete.MinBisection (MinBisectionFeasible)
open MetaMathlibExt.Complexity.NPComplete.PlanarKMeans (RatCode point)
open MetaMathlibExt.Complexity.NPComplete.UnitDiskDominatingSet (unitDiskGraph)

/-- On a decoded instance the decision problem is well-formedness and feasibility. -/
example (i : MaxCutUnitDiskGraphsInstance) :
    minBisectionUnitDiskGraphsDec (bitEncode i) = true ↔
      MaxCutUnitDiskGraphs.WellFormed i ∧ MinBisectionFeasible (toMaxCut i) := by
  simp [minBisectionUnitDiskGraphsDec, bitDecode_bitEncode]

/-- The unit-disk test `dist ≤ 1` compares the squared coordinate differences with `1`. -/
private theorem dist_le_one_iff (p q : RatCode × RatCode) : dist (point p) (point q) ≤ 1 ↔
    ((p.1.val : ℝ) - q.1.val) ^ 2 + ((p.2.val : ℝ) - q.2.val) ^ 2 ≤ 1 := by
  rw [EuclideanSpace.dist_eq, Real.sqrt_le_one]
  simp [point, Fin.sum_univ_two, Real.dist_eq, sq_abs]

/-- The centers `(0, 0)` and `(1, 0)`, at distance exactly `1`. -/
private abbrev near : List (RatCode × RatCode) :=
  [(((0, 0), 1), ((0, 0), 1)), (((1, 0), 1), ((0, 0), 1))]

/-- The centers `(0, 0)` and `(2, 0)`, at distance `2`. -/
private abbrev far : List (RatCode × RatCode) :=
  [(((0, 0), 1), ((0, 0), 1)), (((2, 0), 1), ((0, 0), 1))]

/-- A rational code is the difference of its numerator parts over its denominator. -/
example : RatCode.val ((0, 3), 2) = -3 / 2 := by norm_num [RatCode.val]

/-- The unit disk graph of `near` is the single edge `0 - 1`: distance `1` counts as adjacent. -/
private theorem near_graph :
    Cslib.Complexity.Karp.edgeGraph near.length [(0, 1)] = unitDiskGraph near := by
  ext u v
  simp only [unitDiskGraph, Cslib.Complexity.Karp.edgeGraph, SimpleGraph.fromRel_adj]
  fin_cases u <;> fin_cases v <;> norm_num [dist_le_one_iff, RatCode.val]

/-- The centers of `far` are more than `1` apart, so its unit disk graph has no edge. -/
private theorem far_graph :
    Cslib.Complexity.Karp.edgeGraph far.length [(0, 1)] ≠ unitDiskGraph far := by
  intro h
  have h01 := congrArg (fun G : SimpleGraph (Fin far.length) => G.Adj 0 1) h
  simp only [unitDiskGraph, Cslib.Complexity.Karp.edgeGraph, SimpleGraph.fromRel_adj] at h01
  norm_num [dist_le_one_iff, RatCode.val] at h01

/-- The centers of `near` are distinct and have positive denominators. -/
private theorem near_ok : (∀ p ∈ near, 0 < p.1.2 ∧ 0 < p.2.2) ∧
    (near.map fun p => (p.1.val, p.2.val)).Nodup :=
  ⟨by decide, by norm_num [RatCode.val]⟩

/-- The two adjacent centers with bound `K > 0` form a well-formed instance. -/
private theorem near_wellFormed (K : ℕ) (hK : 0 < K) :
    MaxCutUnitDiskGraphs.WellFormed (near, [(0, 1)], K) :=
  ⟨near_ok.1, near_ok.2,
    (show MaxCut.WellFormed ((2, [(0, 1)], 0) : MaxCut.MaxCutInstance) by
      unfold MaxCut.WellFormed; decide), near_graph, hK⟩

/-- Three centers `(0, 0)`, `(1/2, 0)` and `(0, 1/2)`, pairwise at most `1` apart. -/
private abbrev triP : List (RatCode × RatCode) :=
  [(((0, 0), 1), ((0, 0), 1)), (((1, 0), 2), ((0, 0), 1)), (((0, 0), 1), ((1, 0), 2))]

/-- The edges of the triangle. -/
private abbrev triE : List (ℕ × ℕ) := [(0, 1), (1, 2), (0, 2)]

/-- The unit disk graph of `triP` is the triangle. -/
private theorem tri_graph :
    Cslib.Complexity.Karp.edgeGraph triP.length triE = unitDiskGraph triP := by
  ext u v
  simp only [unitDiskGraph, Cslib.Complexity.Karp.edgeGraph, SimpleGraph.fromRel_adj]
  fin_cases u <;> fin_cases v <;> norm_num [dist_le_one_iff, RatCode.val]

/-- The side `{0}` of two centers is a bisection crossed by one edge, so no two edges cross it. -/
private theorem edge_feasible (P : List (RatCode × RatCode)) (hP : P.length = 2) (K : ℕ)
    (hK : 1 ≤ K) : MinBisectionFeasible (toMaxCut (P, [(0, 1)], K)) := by
  refine ⟨{0}, fun v hv => by simp only [Finset.mem_singleton] at hv; simp [toMaxCut, hP, hv],
    by simp [toMaxCut, hP], ?_⟩
  rintro ⟨cut, hs, hlen, -⟩
  have := hs.length_le
  simp only [toMaxCut, List.length_cons, List.length_nil] at this hlen
  omega

/-- Two unit disks touching at distance `1` with bound `1`: the decision problem accepts. -/
example : minBisectionUnitDiskGraphsDec (bitEncode ((near, [(0, 1)], 1) :
    MaxCutUnitDiskGraphsInstance)) = true := by
  simp [minBisectionUnitDiskGraphsDec, bitDecode_bitEncode, near_wellFormed 1 (by decide),
    edge_feasible near rfl 1 le_rfl]

/-- Every bisection of the triangle puts one vertex on one side and crosses two edges, so the
bound `1` is infeasible. -/
private theorem tri_not_feasible : ¬ MinBisectionFeasible (toMaxCut (triP, triE, 1)) := by
  rintro ⟨S, hS, hcard, hno⟩
  change S.card = 1 at hcard
  obtain ⟨a, rfl⟩ := Finset.card_eq_one.mp hcard
  have ha : a < 3 := hS a (by simp)
  interval_cases a
  · exact hno ⟨[(0, 1), (0, 2)], by decide, rfl, by decide⟩
  · exact hno ⟨[(0, 1), (1, 2)], by decide, rfl, by decide⟩
  · exact hno ⟨[(1, 2), (0, 2)], by decide, rfl, by decide⟩

/-- Unlike MINIMUM BISECTION, no even vertex count is required: the triangle of three unit disks
is well formed, and the decision problem rejects the bound `1`. -/
example : MaxCutUnitDiskGraphs.WellFormed (triP, triE, 1) ∧
    minBisectionUnitDiskGraphsDec (bitEncode ((triP, triE, 1) :
      MaxCutUnitDiskGraphsInstance)) = false :=
  ⟨⟨by decide, by norm_num [RatCode.val], by unfold MaxCut.WellFormed toMaxCut; decide, tri_graph,
    by decide⟩, by simp [minBisectionUnitDiskGraphsDec, bitDecode_bitEncode, tri_not_feasible]⟩

/-- The edge list must be the unit disk graph: an edge between centers `2` apart is feasible,
but malformed. -/
example : MinBisectionFeasible (toMaxCut (far, [(0, 1)], 1)) ∧
    minBisectionUnitDiskGraphsDec (bitEncode ((far, [(0, 1)], 1) :
      MaxCutUnitDiskGraphsInstance)) = false := by
  have h : ¬ MaxCutUnitDiskGraphs.WellFormed (far, [(0, 1)], 1) := fun h => far_graph h.2.2.2.1
  exact ⟨edge_feasible far rfl 1 le_rfl,
    by simp [minBisectionUnitDiskGraphsDec, bitDecode_bitEncode, h]⟩

/-- A lone continuation bit decodes to no instance and is rejected. -/
example : minBisectionUnitDiskGraphsDec [true] = false := by
  have h : bitDecode (α := MaxCutUnitDiskGraphsInstance) [true] = none := rfl
  simp [minBisectionUnitDiskGraphsDec, h]

end MetaMathlibExt.Complexity.NPComplete.MinBisectionUnitDiskGraphs
