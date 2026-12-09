/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import CSLibExt.Complexity.NPComplete.DirectedPathCoverDefs

namespace MetaMathlibExt.Complexity.NPComplete.DirectedPathCover

open MetaMathlibExt.BitstringEncoding (bitDecode bitDecode_bitEncode bitEncode)

/-- On a decoded instance the decision problem is well-formedness and feasibility. -/
example (i : DirectedPathCoverInstance) :
    directedPathCoverDec (bitEncode i) = true ↔ WellFormed i ∧ DirectedPathCoverFeasible i := by
  simp [directedPathCoverDec, bitDecode_bitEncode]

/-- The arc `0 → 1` and the bound `K` on the number of paths. -/
private abbrev arc (K : ℕ) : DirectedPathCoverInstance := (2, [(0, 1)], K)

/-- Two vertices with no arcs and the bound `K`. -/
private abbrev noArc (K : ℕ) : DirectedPathCoverInstance := (2, [], K)

/-- Adjacency follows the arc's direction. -/
example : DAdj [(0, 1)] 0 1 = true ∧ DAdj [(0, 1)] 1 0 = false := by decide

/-- The single path `[0, 1]` covers both vertices. -/
private theorem arc_feasible : DirectedPathCoverFeasible (arc 1) := by
  refine ⟨[[0, 1]], by decide, ?_, by decide⟩
  intro p hp
  simp only [List.mem_singleton] at hp
  subst hp
  refine ⟨by decide, by decide, fun j hj => ?_⟩
  obtain rfl : j = 0 := by simp at hj; omega
  decide

/-- One path would have to contain `0` and `1` next to each other, but there is no arc. -/
private theorem noArc_one_infeasible : ¬ DirectedPathCoverFeasible (noArc 1) := by
  rintro ⟨paths, hlen, hpaths, hcov⟩
  obtain ⟨p, hp, h0, -⟩ := hcov 0 (by decide)
  obtain ⟨p', hp', h1, -⟩ := hcov 1 (by decide)
  have hpp : p' = p := by
    rcases paths with _ | ⟨x, _ | ⟨y, t⟩⟩
    · simp at hp
    · simp at hp hp'; rw [hp, hp']
    · simp at hlen
  subst hpp
  obtain ⟨-, -, hadj⟩ := hpaths p' hp
  rcases p' with _ | ⟨a, _ | ⟨b, rest⟩⟩
  · simp at h0
  · simp at h0 h1; omega
  · have := hadj 0 (by simp)
    simp [DAdj] at this

/-- Two one-vertex paths cover the arcless digraph when `K = 2`. -/
example : DirectedPathCoverFeasible (noArc 2) := by
  refine ⟨[[0], [1]], by decide, ?_, by decide⟩
  intro p hp
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
  rcases hp with rfl | rfl <;> exact ⟨by decide, by decide, fun j hj => by simp at hj⟩

/-- The decision problem accepts the encoding of `arc 1`. -/
example : directedPathCoverDec (bitEncode (arc 1)) = true := by
  have hw : WellFormed (arc 1) := by unfold WellFormed; decide
  simp [directedPathCoverDec, bitDecode_bitEncode, hw, arc_feasible]

/-- It rejects the encoding of the well-formed instance `noArc 1`. -/
example : WellFormed (noArc 1) ∧ directedPathCoverDec (bitEncode (noArc 1)) = false := by
  refine ⟨by unfold WellFormed; decide, ?_⟩
  simp [directedPathCoverDec, bitDecode_bitEncode, noArc_one_infeasible]

/-- Malformed: a loop at `0`. The feasibility predicate alone accepts the instance with the
path `[0]`. -/
example : DirectedPathCoverFeasible (1, [(0, 0)], 1) ∧
    ¬ WellFormed ((1, [(0, 0)], 1) : DirectedPathCoverInstance) := by
  refine ⟨⟨[[0]], by decide, ?_, by decide⟩, by unfold WellFormed; decide⟩
  intro p hp
  simp only [List.mem_singleton] at hp
  subst hp
  exact ⟨by decide, by decide, fun j hj => by simp at hj⟩

/-- Malformed: a repeated arc and an arc out of range. -/
example : ¬ WellFormed ((2, [(0, 1), (0, 1)], 1) : DirectedPathCoverInstance) ∧
    ¬ WellFormed ((2, [(0, 5)], 1) : DirectedPathCoverInstance) := by
  unfold WellFormed; decide

/-- A lone continuation bit decodes to no instance and is rejected. -/
example : directedPathCoverDec [true] = false := by
  have h : bitDecode (α := DirectedPathCoverInstance) [true] = none := rfl
  simp [directedPathCoverDec, h]

end MetaMathlibExt.Complexity.NPComplete.DirectedPathCover
