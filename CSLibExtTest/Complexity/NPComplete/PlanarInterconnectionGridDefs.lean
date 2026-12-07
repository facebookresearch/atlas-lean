/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import CSLibExt.Complexity.NPComplete.PlanarInterconnectionGridDefs
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Tactic.FinCases

namespace MetaMathlibExt.Complexity.NPComplete.PlanarInterconnectionGrid

open MetaMathlibExt.BitstringEncoding (bitDecode bitDecode_bitEncode bitEncode)

/-- The decision problem accepts an encoded instance exactly when it is well formed and feasible. -/
private theorem dec_bitEncode (i : PlanarInterconnectionGridInstance) :
    planarInterconnectionGridDec (bitEncode i) = true ↔ WellFormed i ∧ PlanarInterconnectionGridFeasible i := by
  simp [planarInterconnectionGridDec, bitDecode_bitEncode]

/-- The pair joining `(0, 0)` to `(1, 0)`. -/
private abbrev step : PlanarInterconnectionGridInstance := [(((0, 0), (0, 0)), ((1, 0), (0, 0)))]

/-- `toSite` subtracts the negative part of each coordinate from its positive part. -/
example : toSite ((3, 1), (0, 2)) = ![2, -2] := by
  ext i; fin_cases i <;> rfl

/-- The neighbours `(0, 0)` and `(1, 0)` are joined by their one-edge path. -/
example : planarInterconnectionGridDec (bitEncode step) = true := by
  have : Subsingleton (Fin (List.length step)) := inferInstanceAs (Subsingleton (Fin 1))
  have hadj : (StatMech.Lattice.hypercubicLattice 2).Adj (toSite ((0, 0), (0, 0)))
      (toSite ((1, 0), (0, 0))) := by
    simp [toSite, Fin.sum_univ_two]
  refine (dec_bitEncode _).2 ⟨by unfold WellFormed; decide, fun j => ?_, fun j => ?_, ?_⟩
  · obtain rfl : j = 0 := Subsingleton.elim _ _
    exact .cons hadj .nil
  · obtain rfl : j = 0 := Subsingleton.elim _ _
    exact SimpleGraph.Walk.IsPath.cons .nil (by simpa using hadj.ne)
  · intro j l h
    exact absurd (Subsingleton.elim j l) h

/-- A pair whose two points coincide is malformed, although its one-point path joins them. -/
example :
    PlanarInterconnectionGridFeasible
        ([(((0, 0), (0, 0)), ((0, 0), (0, 0)))] : PlanarInterconnectionGridInstance) ∧
      planarInterconnectionGridDec
        (bitEncode ([(((0, 0), (0, 0)), ((0, 0), (0, 0)))] : PlanarInterconnectionGridInstance)) =
          false := by
  have : Subsingleton (Fin ([(((0, 0), (0, 0)), ((0, 0), (0, 0)))] :
      PlanarInterconnectionGridInstance).length) := inferInstanceAs (Subsingleton (Fin 1))
  have hw : ¬ WellFormed
      ([(((0, 0), (0, 0)), ((0, 0), (0, 0)))] : PlanarInterconnectionGridInstance) := by
    unfold WellFormed; decide
  refine ⟨⟨fun j => ?_, fun j => ?_, fun j l h => absurd (Subsingleton.elim j l) h⟩,
    by simp [planarInterconnectionGridDec, bitDecode_bitEncode, hw]⟩
  · obtain rfl : j = 0 := Subsingleton.elim _ _
    exact .nil
  · obtain rfl : j = 0 := Subsingleton.elim _ _
    exact .nil

/-- Two pairs sharing the point `(0, 0)` are malformed. -/
example :
    ¬ WellFormed ([(((0, 0), (0, 0)), ((1, 0), (0, 0))), (((0, 0), (0, 0)), ((0, 0), (1, 0)))] :
      PlanarInterconnectionGridInstance) := by
  unfold WellFormed; decide

/-- A lone continuation bit is a truncated instance encoding. -/
example : planarInterconnectionGridDec [true] = false := by
  have h : bitDecode (α := PlanarInterconnectionGridInstance) [true] = none := rfl
  simp [planarInterconnectionGridDec, h]

end MetaMathlibExt.Complexity.NPComplete.PlanarInterconnectionGrid
