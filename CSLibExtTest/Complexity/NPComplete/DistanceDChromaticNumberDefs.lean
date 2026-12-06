/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import CSLibExt.Complexity.NPComplete.DistanceDChromaticNumberDefs
import Mathlib.Tactic.FinCases

namespace MetaMathlibExt.Complexity.NPComplete.DistanceDChromaticNumber

open GraphColoring (GraphColoringInstance Graph)
open MetaMathlibExt.BitstringEncoding (bitDecode bitDecode_bitEncode bitEncode)

/-- On a decoded instance the decision problem is well-formedness and feasibility. -/
example (d : ℕ) (i : GraphColoringInstance) :
    distanceDChromaticNumberDec d (bitEncode i) = true ↔
      WellFormed i ∧ DistanceDChromaticNumberFeasible d i := by
  simp [distanceDChromaticNumberDec, bitDecode_bitEncode]

/-- The path `0 - 1 - 2` with `K` colours. -/
private abbrev path (K : ℕ) : GraphColoringInstance := (3, [(0, 1), (1, 2)], K)

/-- A walk between distinct non-adjacent vertices has length at least `2`. -/
private theorem two_le_length {V : Type} {G : SimpleGraph V} {u v : V} (huv : u ≠ v)
    (hn : ¬ G.Adj u v) (p : G.Walk u v) : 2 ≤ p.length := by
  cases p with
  | nil => exact absurd rfl huv
  | cons h q =>
    cases q with
    | nil => exact absurd h hn
    | cons _ _ => simp

/-- For distance `1` the colouring `0, 1, 0` works: the two ends are not adjacent. -/
private theorem path_d1_feasible : DistanceDChromaticNumberFeasible 1 (path 2) := by
  refine ⟨fun v => if (v : ℕ) = 1 then 1 else 0, fun u v huv hc p _ => ?_⟩
  have key : ∀ u v : Fin 3, u ≠ v → (if (u : ℕ) = 1 then (1 : Fin 2) else 0) =
      (if (v : ℕ) = 1 then 1 else 0) → ¬ (Graph (path 2)).Adj u v := by
    simp only [Graph, Cslib.Complexity.Karp.edgeGraph, SimpleGraph.fromRel_adj]
    decide
  exact two_le_length huv (key u v huv hc) p

/-- With distance `1` and two colours the decision problem accepts the path. -/
example : distanceDChromaticNumberDec 1 (bitEncode (path 2)) = true := by
  have hw : WellFormed (path 2) := by unfold WellFormed GraphColoring.WellFormed; decide
  simp [distanceDChromaticNumberDec, bitDecode_bitEncode, hw, path_d1_feasible]

/-- Any two vertices of the path are joined by a path of length at most `2`. -/
private theorem path_close : ∀ u v : Fin 3, u ≠ v →
    ∃ p : (Graph (path 2)).Walk u v, p.IsPath ∧ p.length ≤ 2 := by
  have a01 : (Graph (path 2)).Adj 0 1 := by simp [Graph, Cslib.Complexity.Karp.edgeGraph]
  have a12 : (Graph (path 2)).Adj 1 2 := by simp [Graph, Cslib.Complexity.Karp.edgeGraph]
  intro u v huv
  fin_cases u <;> fin_cases v
  · exact absurd rfl huv
  · exact ⟨.cons a01 .nil, by simp, by simp⟩
  · exact ⟨.cons a01 (.cons a12 .nil), by simp [SimpleGraph.Walk.isPath_def], by simp⟩
  · exact ⟨.cons a01.symm .nil, by simp, by simp⟩
  · exact absurd rfl huv
  · exact ⟨.cons a12 .nil, by simp, by simp⟩
  · exact ⟨.cons a12.symm (.cons a01.symm .nil), by simp [SimpleGraph.Walk.isPath_def],
      by simp⟩
  · exact ⟨.cons a12.symm .nil, by simp, by simp⟩
  · exact absurd rfl huv

/-- For distance `2` two colours on three vertices fail: two vertices share a colour and are
within distance `2`. -/
private theorem path_d2_infeasible : ¬ DistanceDChromaticNumberFeasible 2 (path 2) := by
  rintro ⟨c, h⟩
  have pigeon : ∀ c : Fin 3 → Fin 2, ∃ u v, u ≠ v ∧ c u = c v := by decide
  obtain ⟨u, v, huv, hc⟩ := pigeon c
  obtain ⟨p, hp, hl⟩ := path_close u v huv
  have := h u v huv hc p hp
  omega

/-- With distance `2` the decision problem rejects the well-formed path with two colours. -/
example : WellFormed (path 2) ∧ distanceDChromaticNumberDec 2 (bitEncode (path 2)) = false := by
  refine ⟨by unfold WellFormed GraphColoring.WellFormed; decide, ?_⟩
  simp [distanceDChromaticNumberDec, bitDecode_bitEncode, path_d2_infeasible]

/-- Three colours on three vertices meet any distance. -/
example : DistanceDChromaticNumberFeasible 2 (path 3) :=
  ⟨fun v => v, fun _ _ huv hc => absurd hc huv⟩

/-- More colours than vertices make the edge feasible, but well-formedness requires `K ≤ n`. -/
example : DistanceDChromaticNumberFeasible 1 ((2, [(0, 1)], 3) : GraphColoringInstance) ∧
    ¬ WellFormed ((2, [(0, 1)], 3) : GraphColoringInstance) := by
  refine ⟨⟨fun v => ⟨v, by have := v.2; change (v : ℕ) < 2 at this; change (v : ℕ) < 3; omega⟩,
    fun u v huv hc => absurd (Fin.ext ?_) huv⟩,
    by unfold WellFormed GraphColoring.WellFormed; decide⟩
  simpa using congrArg Fin.val hc

/-- The empty graph with no colours is feasible, but well-formedness requires `0 < K`. -/
example : DistanceDChromaticNumberFeasible 1 ((0, [], 0) : GraphColoringInstance) ∧
    ¬ WellFormed ((0, [], 0) : GraphColoringInstance) :=
  ⟨⟨fun v => v.elim0, fun u => u.elim0⟩, by unfold WellFormed GraphColoring.WellFormed; decide⟩

/-- A lone continuation bit decodes to no instance and is rejected. -/
example (d : ℕ) : distanceDChromaticNumberDec d [true] = false := by
  have h : bitDecode (α := GraphColoringInstance) [true] = none := rfl
  simp [distanceDChromaticNumberDec, h]

end MetaMathlibExt.Complexity.NPComplete.DistanceDChromaticNumber
