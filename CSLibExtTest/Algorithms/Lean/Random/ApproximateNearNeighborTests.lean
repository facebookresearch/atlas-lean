/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import CSLibExt.Algorithms.Lean.Random.ApproximateNearNeighbor
import Mathlib.Data.Finset.Insert
import Mathlib.Tactic.NormNum
import Mathlib.Topology.MetricSpace.Basic

/-!
# Tests for approximate near-neighbour responses

The real-line examples compute distances on both boundaries, reject a point beyond the
approximation radius on a promised query, and check responses without a promised witness.
-/

open Cslib.Algorithms.Lean

private noncomputable def points : Finset ℝ := {1, 2, 3}

private def radius : Set.Ioi (0 : ℝ) := ⟨1, by change (0 : ℝ) < 1; norm_num⟩

private def factor : Set.Ioi (1 : ℝ) := ⟨2, by change (1 : ℝ) < 2; norm_num⟩

private noncomputable def boundaryPoint : ↥points := ⟨2, by simp [points]⟩

private noncomputable def farPoint : ↥points := ⟨3, by simp [points]⟩

private lemma nearZero : ∃ p ∈ points, dist (0 : ℝ) p ≤ (radius : ℝ) := by
  refine ⟨1, by simp [points], ?_⟩
  change dist (0 : ℝ) 1 ≤ 1
  norm_num [Real.dist_eq]

private lemma notNearSix : ¬ ∃ p ∈ points, dist (6 : ℝ) p ≤ (radius : ℝ) := by
  rintro ⟨p, hp, hdist⟩
  simp only [points, Finset.mem_insert, Finset.mem_singleton] at hp
  change dist (6 : ℝ) p ≤ 1 at hdist
  rcases hp with rfl | rfl | rfl <;> norm_num [Real.dist_eq] at hdist

-- The witness at distance 1 makes the query promised, and returning a point at distance 2 is valid.
example : IsApproximateNearNeighborResponse points radius factor 0 (some boundaryPoint) := by
  rw [isApproximateNearNeighborResponse_some_iff]
  intro _
  change dist (0 : ℝ) 2 ≤ 2 * 1
  norm_num [Real.dist_eq]

example : ¬ IsApproximateNearNeighborResponse points radius factor 0 (some farPoint) := by
  rw [isApproximateNearNeighborResponse_some_iff]
  intro h
  have hdist : dist (0 : ℝ) 3 ≤ 2 * 1 := h nearZero
  norm_num [Real.dist_eq] at hdist

example : ¬ IsApproximateNearNeighborResponse points radius factor 0 none := by
  rw [not_isApproximateNearNeighborResponse_none_iff]
  exact nearZero

example : IsApproximateNearNeighborResponse points radius factor 6 none := by
  by_contra h
  exact notNearSix ((not_isApproximateNearNeighborResponse_none_iff _ _ _ _).mp h)

-- Even a point farther than 2 is allowed when the query has no witness within 1.
example : IsApproximateNearNeighborResponse points radius factor 6 (some farPoint) := by
  rw [isApproximateNearNeighborResponse_some_iff]
  intro h
  exact (notNearSix h).elim

example : IsApproximateNearNeighborResponse (∅ : Finset ℝ) radius factor 0 none := by
  by_contra h
  obtain ⟨p, hp, _⟩ := (not_isApproximateNearNeighborResponse_none_iff _ _ _ _).mp h
  exact Finset.notMem_empty p hp

-- Client: an index correct for every query cannot miss at 0 on this data set.
example (query : ℝ → Option ↥points)
    (hquery : ∀ q, IsApproximateNearNeighborResponse points radius factor q (query q)) :
    query 0 ≠ none := by
  intro hnone
  have h := hquery 0
  rw [hnone] at h
  exact ((not_isApproximateNearNeighborResponse_none_iff _ _ _ _).mpr nearZero) h

#print axioms Cslib.Algorithms.Lean.IsApproximateNearNeighborResponse
#print axioms Cslib.Algorithms.Lean.isApproximateNearNeighborResponse_some_iff
#print axioms Cslib.Algorithms.Lean.not_isApproximateNearNeighborResponse_none_iff
