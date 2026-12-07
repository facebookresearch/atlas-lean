/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import CSLibExt.Complexity.NPComplete.MaxBisectionUnitDiskDefs
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.IntervalCases

namespace MetaMathlibExt.Complexity.NPComplete.MaxBisectionUnitDisk

open MetaMathlibExt.BitstringEncoding (bitDecode bitDecode_bitEncode bitEncode)
open MetaMathlibExt.Complexity.NPComplete.MaxCutUnitDiskGraphs
open MetaMathlibExt.Complexity.NPComplete.PlanarKMeans (RatCode point)
open MetaMathlibExt.Complexity.NPComplete.UnitDiskDominatingSet (unitDiskGraph)

/-- On a decoded instance the decision problem is well-formedness and feasibility. -/
example (i : MaxCutUnitDiskGraphsInstance) :
    maxBisectionUnitDiskDec (bitEncode i) = true ↔
      MaxCutUnitDiskGraphs.WellFormed i ∧ MaxBisectionUnitDiskFeasible i := by
  simp [maxBisectionUnitDiskDec, bitDecode_bitEncode]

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

/-- A unit-disk star: the center `(0, 0)` and the leaves `(1, 0)`, `(-1, 0)` and `(0, 1)`, which
are pairwise more than `1` apart. -/
private abbrev starP : List (RatCode × RatCode) :=
  [(((0, 0), 1), ((0, 0), 1)), (((1, 0), 1), ((0, 0), 1)), (((0, 1), 1), ((0, 0), 1)),
    (((0, 0), 1), ((1, 0), 1))]

/-- The edges of the star with center `0`. -/
private abbrev starE : List (ℕ × ℕ) := [(0, 1), (0, 2), (0, 3)]

/-- The unit disk graph of `starP` is the star. -/
private theorem star_graph :
    Cslib.Complexity.Karp.edgeGraph starP.length starE = unitDiskGraph starP := by
  ext u v
  simp only [unitDiskGraph, Cslib.Complexity.Karp.edgeGraph, SimpleGraph.fromRel_adj]
  fin_cases u <;> fin_cases v <;> norm_num [dist_le_one_iff, RatCode.val]

/-- The star with bound `3` is a well-formed unit disk instance. -/
private theorem star_wellFormed : MaxCutUnitDiskGraphs.WellFormed (starP, starE, 3) :=
  ⟨by decide, by norm_num [RatCode.val], by unfold MaxCut.WellFormed toMaxCut; decide, star_graph,
    by decide⟩

/-- The side `{0}` of two centers is a bisection crossed by the edge `(0, 1)`. -/
private theorem edge_feasible (P : List (RatCode × RatCode)) (hP : P.length = 2) (K : ℕ)
    (hK : K ≤ 1) : MaxBisectionUnitDiskFeasible (P, [(0, 1)], K) :=
  ⟨{0}, fun v hv => by simp only [Finset.mem_singleton] at hv; simp [toMaxCut, hP, hv],
    by simp [toMaxCut, hP], [(0, 1)], List.Sublist.refl _, by simpa [toMaxCut] using hK,
    by decide⟩

/-- Two unit disks touching at distance `1` with bound `1`: the decision problem accepts. -/
example : maxBisectionUnitDiskDec (bitEncode ((near, [(0, 1)], 1) :
    MaxCutUnitDiskGraphsInstance)) = true := by
  simp [maxBisectionUnitDiskDec, bitDecode_bitEncode, near_wellFormed 1 (by decide),
    edge_feasible near rfl 1 le_rfl]

/-- A graph with one edge has no bisection crossed by two edges. -/
private theorem near_not_feasible_two : ¬ MaxBisectionUnitDiskFeasible (near, [(0, 1)], 2) := by
  rintro ⟨S, -, -, cut, hs, hlen, -⟩
  have := hs.length_le
  simp only [toMaxCut, List.length_cons, List.length_nil] at this hlen
  omega

/-- With bound `2` the instance is well formed but rejected. -/
example : maxBisectionUnitDiskDec (bitEncode ((near, [(0, 1)], 2) :
    MaxCutUnitDiskGraphsInstance)) = false := by
  simp [maxBisectionUnitDiskDec, bitDecode_bitEncode, near_not_feasible_two]

/-- The star has the cut `{0}` crossed by all three edges, but a bisection keeps two vertices on
each side and cuts at most two edges: the well-formed star with bound `3` is rejected. -/
example : MaxCutUnitDiskGraphsFeasible (starP, starE, 3) ∧
    maxBisectionUnitDiskDec (bitEncode ((starP, starE, 3) : MaxCutUnitDiskGraphsInstance)) =
      false := by
  have h : ¬ MaxBisectionUnitDiskFeasible (starP, starE, 3) := by
    rintro ⟨S, hS, hcard, cut, hsub, hlen, hcross⟩
    have hc : cut = starE := hsub.eq_of_length (le_antisymm hsub.length_le hlen)
    subst hc
    have h1 := hcross (0, 1) (by simp)
    have h2 := hcross (0, 2) (by simp)
    have h3 := hcross (0, 3) (by simp)
    change S.card = 2 at hcard
    by_cases h0 : 0 ∈ S
    · have hsub' : S ⊆ {0} := fun v hv => by
        have hv4 : v < 4 := hS v hv
        rw [Finset.mem_singleton]
        interval_cases v <;> simp_all
      have := Finset.card_le_card hsub'
      simp only [Finset.card_singleton] at this
      omega
    · have hsub' : ({1, 2, 3} : Finset ℕ) ⊆ S := by
        intro v hv
        simp only [Finset.mem_insert, Finset.mem_singleton] at hv
        rcases hv with rfl | rfl | rfl <;> simp_all
      have := Finset.card_le_card hsub'
      rw [show ({1, 2, 3} : Finset ℕ).card = 3 by decide] at this
      omega
  exact ⟨⟨{0}, by simp [toMaxCut], starE, List.Sublist.refl _, le_rfl, by decide⟩,
    by simp [maxBisectionUnitDiskDec, bitDecode_bitEncode, h]⟩

/-- The edge list must be the unit disk graph: an edge between centers `2` apart is feasible for
the bisection, but malformed. -/
example : MaxBisectionUnitDiskFeasible (far, [(0, 1)], 1) ∧
    maxBisectionUnitDiskDec (bitEncode ((far, [(0, 1)], 1) :
      MaxCutUnitDiskGraphsInstance)) = false := by
  have h : ¬ MaxCutUnitDiskGraphs.WellFormed (far, [(0, 1)], 1) := fun h => far_graph h.2.2.2.1
  exact ⟨edge_feasible far rfl 1 le_rfl, by simp [maxBisectionUnitDiskDec, bitDecode_bitEncode, h]⟩

/-- A lone continuation bit decodes to no instance and is rejected. -/
example : maxBisectionUnitDiskDec [true] = false := by
  have h : bitDecode (α := MaxCutUnitDiskGraphsInstance) [true] = none := rfl
  simp [maxBisectionUnitDiskDec, h]

end MetaMathlibExt.Complexity.NPComplete.MaxBisectionUnitDisk
