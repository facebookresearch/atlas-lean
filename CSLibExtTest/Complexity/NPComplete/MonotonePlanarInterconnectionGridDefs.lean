/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import CSLibExt.Complexity.NPComplete.MonotonePlanarInterconnectionGridDefs
import Mathlib.Algebra.BigOperators.Fin

namespace MetaMathlibExt.Complexity.NPComplete.MonotonePlanarInterconnectionGrid

open MetaMathlibExt.BitstringEncoding (bitDecode bitDecode_bitEncode bitEncode)
open PlanarInterconnectionGrid (PlanarInterconnectionGridInstance toSite WellFormed)

/-- The decision problem accepts an encoded instance exactly when it is well formed and feasible. -/
private theorem dec_bitEncode (i : PlanarInterconnectionGridInstance) :
    monotonePlanarInterconnectionGridDec (bitEncode i) = true ↔ WellFormed i ∧ MonotonePlanarInterconnectionGridFeasible i := by
  simp [monotonePlanarInterconnectionGridDec, bitDecode_bitEncode]

/-- The pair joining `(0, 0)` to `(1, 0)`. -/
private abbrev step : PlanarInterconnectionGridInstance := [(((0, 0), (0, 0)), ((1, 0), (0, 0)))]

/-- `(0, 0)` and `(1, 0)` are neighbours in the grid. -/
private theorem adj_step : (StatMech.Lattice.hypercubicLattice 2).Adj (toSite ((0, 0), (0, 0)))
    (toSite ((1, 0), (0, 0))) := by
  simp [toSite, Fin.sum_univ_two]

/-- The one-edge path from `(0, 0)` to `(1, 0)` is horizontally monotone. -/
private theorem monotone_step :
    IsHorizontallyMonotone (.cons adj_step .nil :
      (StatMech.Lattice.hypercubicLattice 2).Walk (toSite ((0, 0), (0, 0)))
        (toSite ((1, 0), (0, 0)))) := by
  refine Or.inl fun a b hab => ?_
  rcases a with _ | a <;> rcases b with _ | b
  · rfl
  · dsimp only
    rw [SimpleGraph.Walk.getVert_of_length_le (i := b + 1) _ (by simp)]
    simp [toSite]
  · omega
  · dsimp only
    rw [SimpleGraph.Walk.getVert_of_length_le _ (by simp),
      SimpleGraph.Walk.getVert_of_length_le _ (by simp)]

/-- The neighbours `(0, 0)` and `(1, 0)` are joined by a horizontally monotone path. -/
example : monotonePlanarInterconnectionGridDec (bitEncode step) = true := by
  have : Subsingleton (Fin (List.length step)) := inferInstanceAs (Subsingleton (Fin 1))
  refine (dec_bitEncode _).2 ⟨by unfold WellFormed; decide, fun j => ?_, fun j => ?_, ?_⟩
  · obtain rfl : j = 0 := Subsingleton.elim _ _
    exact .cons adj_step .nil
  · obtain rfl : j = 0 := Subsingleton.elim _ _
    exact ⟨SimpleGraph.Walk.IsPath.cons .nil (by simpa using adj_step.ne), monotone_step⟩
  · intro j l h
    exact absurd (Subsingleton.elim j l) h

/-- A walk that steps right and then back left is not horizontally monotone. -/
example (h₁ : (StatMech.Lattice.hypercubicLattice 2).Adj ![0, 0] ![1, 0])
    (h₂ : (StatMech.Lattice.hypercubicLattice 2).Adj ![1, 0] ![0, 0]) :
    ¬ IsHorizontallyMonotone (.cons h₁ (.cons h₂ .nil)) := by
  rintro (h | h)
  · have := h (show 1 ≤ 2 by decide)
    simp at this
  · have := h (show 0 ≤ 1 by decide)
    simp at this

/-- A pair whose two points coincide is malformed. -/
example :
    monotonePlanarInterconnectionGridDec
        (bitEncode ([(((0, 0), (0, 0)), ((0, 0), (0, 0)))] : PlanarInterconnectionGridInstance)) =
          false := by
  have hw : ¬ WellFormed
      ([(((0, 0), (0, 0)), ((0, 0), (0, 0)))] : PlanarInterconnectionGridInstance) := by
    unfold WellFormed; decide
  simp [monotonePlanarInterconnectionGridDec, bitDecode_bitEncode, hw]

/-- A lone continuation bit is a truncated instance encoding. -/
example : monotonePlanarInterconnectionGridDec [true] = false := by
  have h : bitDecode (α := PlanarInterconnectionGridInstance) [true] = none := rfl
  simp [monotonePlanarInterconnectionGridDec, h]

end MetaMathlibExt.Complexity.NPComplete.MonotonePlanarInterconnectionGrid
