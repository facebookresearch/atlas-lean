/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import CSLibExt.Complexity.NPComplete.MaxCutUnitDiskGraphsDefs
import Mathlib.Tactic.FinCases

namespace MetaMathlibExt.Complexity.NPComplete.MaxCutUnitDiskGraphs

open MetaMathlibExt.BitstringEncoding (bitDecode bitDecode_bitEncode bitEncode)
open MetaMathlibExt.Complexity.NPComplete.PlanarKMeans (RatCode point)
open MetaMathlibExt.Complexity.NPComplete.UnitDiskDominatingSet (unitDiskGraph)

/-- On a decoded instance the decision problem is well-formedness and feasibility. -/
example (i : MaxCutUnitDiskGraphsInstance) :
    maxCutUnitDiskGraphsDec (bitEncode i) = true ↔
      WellFormed i ∧ MaxCutUnitDiskGraphsFeasible i := by
  simp [maxCutUnitDiskGraphsDec, bitDecode_bitEncode]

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
private theorem near_wellFormed (K : ℕ) (hK : 0 < K) : WellFormed (near, [(0, 1)], K) :=
  ⟨near_ok.1, near_ok.2,
    (show MaxCut.WellFormed ((2, [(0, 1)], 0) : MaxCut.MaxCutInstance) by
      unfold MaxCut.WellFormed; decide), near_graph, hK⟩

/-- The side `{0}` is crossed by the edge `(0, 1)`. -/
private theorem edge_feasible (P : List (RatCode × RatCode)) (hP : 2 ≤ P.length) (K : ℕ)
    (hK : K ≤ 1) : MaxCutUnitDiskGraphsFeasible (P, [(0, 1)], K) :=
  ⟨{0}, fun v hv => by simp only [Finset.mem_singleton] at hv; simp [toMaxCut]; omega, [(0, 1)],
    List.Sublist.refl _, by simpa [toMaxCut] using hK, by decide⟩

/-- Two unit disks touching at distance `1` with bound `1`: the decision problem accepts. -/
example : maxCutUnitDiskGraphsDec (bitEncode ((near, [(0, 1)], 1) :
    MaxCutUnitDiskGraphsInstance)) = true := by
  simp [maxCutUnitDiskGraphsDec, bitDecode_bitEncode, near_wellFormed 1 (by decide),
    edge_feasible near (by decide) 1 le_rfl]

/-- A graph with one edge has no cut of two edges. -/
private theorem near_not_feasible_two : ¬ MaxCutUnitDiskGraphsFeasible (near, [(0, 1)], 2) := by
  rintro ⟨S, -, cut, hs, hlen, -⟩
  have := hs.length_le
  simp only [toMaxCut, List.length_cons, List.length_nil] at this hlen
  omega

/-- With bound `2` the instance is well formed but rejected. -/
example : maxCutUnitDiskGraphsDec (bitEncode ((near, [(0, 1)], 2) :
    MaxCutUnitDiskGraphsInstance)) = false := by
  simp [maxCutUnitDiskGraphsDec, bitDecode_bitEncode, near_not_feasible_two]

/-- The edge list must be the unit disk graph: listing an edge between centers `2` apart is
feasible for the cut, but malformed. -/
example : MaxCutUnitDiskGraphsFeasible (far, [(0, 1)], 1) ∧
    maxCutUnitDiskGraphsDec (bitEncode ((far, [(0, 1)], 1) :
      MaxCutUnitDiskGraphsInstance)) = false := by
  have h : ¬ WellFormed (far, [(0, 1)], 1) := fun h => far_graph h.2.2.2.1
  exact ⟨edge_feasible far (by decide) 1 le_rfl,
    by simp [maxCutUnitDiskGraphsDec, bitDecode_bitEncode, h]⟩

/-- The bound must be positive: the bound `0` is feasible but malformed. -/
example : MaxCutUnitDiskGraphsFeasible (near, [(0, 1)], 0) ∧ ¬ WellFormed (near, [(0, 1)], 0) :=
  ⟨edge_feasible near (by decide) 0 (by decide), fun h => absurd h.2.2.2.2 (by decide)⟩

/-- Two equal centers are not distinct points of the plane. -/
example : ¬ WellFormed ([(((0, 0), 1), ((0, 0), 1)), (((0, 0), 2), ((0, 0), 1))], [], 1) := by
  rintro ⟨-, h, -⟩
  norm_num [RatCode.val] at h

/-- A denominator must be positive. -/
example : ¬ WellFormed ([(((1, 0), 0), ((0, 0), 1))], [], 1) := fun h =>
  absurd (h.1 (((1, 0), 0), ((0, 0), 1)) (by simp)).1 (by decide)

/-- A lone continuation bit decodes to no instance and is rejected. -/
example : maxCutUnitDiskGraphsDec [true] = false := by
  have h : bitDecode (α := MaxCutUnitDiskGraphsInstance) [true] = none := rfl
  simp [maxCutUnitDiskGraphsDec, h]

end MetaMathlibExt.Complexity.NPComplete.MaxCutUnitDiskGraphs
