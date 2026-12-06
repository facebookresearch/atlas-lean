/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import CSLibExt.Complexity.NPComplete.IntersectionGraphForSegmentsOnAGridDefs
import Mathlib.Tactic.FinCases

namespace MetaMathlibExt.Complexity.NPComplete.IntersectionGraphForSegmentsOnAGrid

open MetaMathlibExt.BitstringEncoding (bitDecode bitDecode_bitEncode bitEncode)

/-- An edge on a `1 × 2` grid. -/
private abbrev edge : IntersectionGraphForSegmentsOnAGridInstance := (2, [(0, 1)], 1, 2)

/-- Two isolated vertices on a `1 × 1` grid. -/
private abbrev pair : IntersectionGraphForSegmentsOnAGridInstance := (2, [], 1, 1)

/-- The decision problem accepts exactly the encodings of well-formed feasible instances. -/
example (i : IntersectionGraphForSegmentsOnAGridInstance) :
    intersectionGraphForSegmentsOnAGridDec (bitEncode i) = true ↔
      WellFormed i ∧ IntersectionGraphForSegmentsOnAGridFeasible i := by
  simp [intersectionGraphForSegmentsOnAGridDec, bitDecode_bitEncode]

/-- A segment contains its first endpoint. -/
private theorem start_mem (σ : GridSegment) :
    ((σ.1.1 : ℝ), (σ.1.2 : ℝ)) ∈ segPoints σ :=
  ⟨0, le_rfl, zero_le_one, by simp, by simp⟩

/-- `OnGrid` admits a degenerate one-point segment and rejects a diagonal one. -/
example : OnGrid 1 1 ((1, 1), (1, 1)) ∧ ¬ OnGrid 2 2 ((1, 1), (2, 2)) := by
  unfold OnGrid; decide

/-- The point `(1, 1)` and the vertical segment from `(1, 1)` to `(1, 2)` meet at `(1, 1)`. -/
private theorem edge_feasible : IntersectionGraphForSegmentsOnAGridFeasible edge := by
  let f : Fin 2 → GridSegment := fun v => if v = 0 then ((1, 1), (1, 1)) else ((1, 1), (1, 2))
  refine ⟨f, ?_, ?_, ?_⟩
  · intro a b h
    fin_cases a <;> fin_cases b <;> simp_all [f]
  · intro v
    fin_cases v <;> (unfold OnGrid; decide)
  · intro u v huv
    fin_cases u <;> fin_cases v
    · exact absurd rfl huv
    · exact iff_of_true (by simp [Graph, Cslib.Complexity.Karp.edgeGraph])
        ⟨_, start_mem _, by simpa [f] using start_mem ((1, 1), (1, 2))⟩
    · exact iff_of_true (by simp [Graph, Cslib.Complexity.Karp.edgeGraph])
        ⟨_, start_mem _, by simpa [f] using start_mem ((1, 1), (1, 1))⟩
    · exact absurd rfl huv

/-- The decision problem accepts the edge on the `1 × 2` grid. -/
example : intersectionGraphForSegmentsOnAGridDec (bitEncode edge) = true := by
  have hw : WellFormed edge := by unfold WellFormed; decide
  simp [intersectionGraphForSegmentsOnAGridDec, bitDecode_bitEncode, hw, edge_feasible]

/-- The `1 × 1` grid holds one segment only, so two vertices cannot get distinct segments. -/
private theorem pair_infeasible : ¬ IntersectionGraphForSegmentsOnAGridFeasible pair := by
  rintro ⟨f, hf, hgrid, -⟩
  have g0 : OnGrid 1 1 (f 0) := hgrid 0
  have g1 : OnGrid 1 1 (f 1) := hgrid 1
  unfold OnGrid at g0 g1
  have h : f 0 = f 1 := by
    simp only [Prod.ext_iff]
    omega
  exact absurd (hf h) (by decide)

/-- The decision problem rejects the well-formed pair on the `1 × 1` grid. -/
example : WellFormed pair ∧ intersectionGraphForSegmentsOnAGridDec (bitEncode pair) = false := by
  refine ⟨by unfold WellFormed; decide, ?_⟩
  simp [intersectionGraphForSegmentsOnAGridDec, bitDecode_bitEncode, pair_infeasible]

/-- The empty graph on a grid of width `0` is feasible: there is nothing to place. -/
private theorem empty_feasible : IntersectionGraphForSegmentsOnAGridFeasible
    ((0, [], 0, 1) : IntersectionGraphForSegmentsOnAGridInstance) :=
  ⟨Fin.elim0, fun a => a.elim0, fun v => v.elim0, fun u => u.elim0⟩

/-- Well-formedness requires a positive grid width, so the decision problem rejects it. -/
example : ¬ WellFormed ((0, [], 0, 1) : IntersectionGraphForSegmentsOnAGridInstance) ∧
    intersectionGraphForSegmentsOnAGridDec
      (bitEncode ((0, [], 0, 1) : IntersectionGraphForSegmentsOnAGridInstance)) = false := by
  have hw : ¬ WellFormed ((0, [], 0, 1) : IntersectionGraphForSegmentsOnAGridInstance) := by
    unfold WellFormed; decide
  exact ⟨hw, by simp [intersectionGraphForSegmentsOnAGridDec, bitDecode_bitEncode, hw]⟩

/-- Malformed: a grid of height `0`, and an edge listed in both directions. -/
example : ¬ WellFormed ((1, [], 1, 0) : IntersectionGraphForSegmentsOnAGridInstance) ∧
    ¬ WellFormed ((2, [(0, 1), (1, 0)], 1, 2) : IntersectionGraphForSegmentsOnAGridInstance) := by
  constructor <;> (unfold WellFormed; decide)

/-- A lone continuation bit is a truncated instance encoding. -/
example : intersectionGraphForSegmentsOnAGridDec [true] = false := by
  have h : bitDecode (α := IntersectionGraphForSegmentsOnAGridInstance) [true] = none := rfl
  simp [intersectionGraphForSegmentsOnAGridDec, h]

end MetaMathlibExt.Complexity.NPComplete.IntersectionGraphForSegmentsOnAGrid
