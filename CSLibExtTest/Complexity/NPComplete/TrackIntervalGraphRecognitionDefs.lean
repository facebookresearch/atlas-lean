/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import CSLibExt.Complexity.NPComplete.TrackIntervalGraphRecognitionDefs
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith

namespace MetaMathlibExt.Complexity.NPComplete.TrackIntervalGraphRecognition

open MetaMathlibExt.BitstringEncoding (bitDecode bitDecode_bitEncode bitEncode)

/-- For a fixed `d`, the decision problem accepts an encoded instance exactly when it is well
formed and feasible. -/
private theorem dec_bitEncode (d : ℕ) (i : TrackIntervalGraphRecognitionInstance) :
    trackIntervalGraphRecognitionDec d (bitEncode i) = true ↔
      WellFormed i ∧ TrackIntervalGraphRecognitionFeasible d i := by
  simp [trackIntervalGraphRecognitionDec, bitDecode_bitEncode]

/-- The single edge `0 - 1` on two vertices. -/
private abbrev edge : TrackIntervalGraphRecognitionInstance := (2, [(0, 1)])

/-- The two vertices of `edge` are adjacent. -/
private theorem edge_adj : (Graph edge).Adj 0 1 := by
  simp [Graph, Cslib.Complexity.Karp.edgeGraph]

/-- One track suffices: the intervals `[0, 1]` and `[1, 2]` meet at `1`. -/
private theorem edge_one_track : TrackIntervalGraphRecognitionFeasible 1 edge := by
  refine ⟨fun v _ => (v : ℝ), fun v _ => (v : ℝ) + 1, fun v j => by linarith, fun u v huv => ?_⟩
  fin_cases u <;> fin_cases v
  · exact absurd rfl huv
  · exact iff_of_true edge_adj ⟨0, 1, by norm_num⟩
  · exact iff_of_true edge_adj.symm ⟨0, 1, by norm_num⟩
  · exact absurd rfl huv

/-- The decision problem with one track accepts the encoding of `edge`. -/
example : trackIntervalGraphRecognitionDec 1 (bitEncode edge) = true :=
  (dec_bitEncode 1 _).2 ⟨by unfold WellFormed; decide, edge_one_track⟩

/-- With no tracks no two vertices are adjacent, so the well-formed `edge` is rejected. -/
example : WellFormed edge ∧ trackIntervalGraphRecognitionDec 0 (bitEncode edge) = false := by
  have hf : ¬ TrackIntervalGraphRecognitionFeasible 0 edge := by
    rintro ⟨l, r, -, h⟩
    obtain ⟨j, -⟩ := (h 0 1 (by decide)).1 edge_adj
    exact j.elim0
  exact ⟨by unfold WellFormed; decide, by
    simp [trackIntervalGraphRecognitionDec, bitDecode_bitEncode, hf]⟩

/-- Disjoint intervals `[0, 0]` and `[2, 2]` give two non-adjacent vertices. -/
example : TrackIntervalGraphRecognitionFeasible 1 (2, []) := by
  refine ⟨fun v _ => 2 * (v : ℝ), fun v _ => 2 * (v : ℝ), fun v j => le_rfl, fun u v huv => ?_⟩
  refine iff_of_false (by simp [Graph, Cslib.Complexity.Karp.edgeGraph]) ?_
  rintro ⟨j, x, ⟨h1, h2⟩, h3, h4⟩
  have : (u : ℝ) = v := by linarith
  exact huv (Fin.ext (by exact_mod_cast this))

/-- Malformed: a self-loop. Its graph, one vertex, is an interval graph on any number of tracks,
so `WellFormed` is what rejects the instance. -/
example : TrackIntervalGraphRecognitionFeasible 1 (1, [(0, 0)]) ∧
    trackIntervalGraphRecognitionDec 1
      (bitEncode ((1, [(0, 0)]) : TrackIntervalGraphRecognitionInstance)) = false := by
  have hw : ¬ WellFormed ((1, [(0, 0)]) : TrackIntervalGraphRecognitionInstance) := by
    unfold WellFormed; decide
  refine ⟨⟨fun _ _ => 0, fun _ _ => 0, fun _ _ => le_rfl, fun u v huv =>
    absurd (Subsingleton.elim (α := Fin 1) u v) huv⟩, ?_⟩
  simp [trackIntervalGraphRecognitionDec, bitDecode_bitEncode, hw]

/-- Malformed: an edge listed in both orientations, and an endpoint out of range. -/
example : ¬ WellFormed ((2, [(0, 1), (1, 0)]) : TrackIntervalGraphRecognitionInstance) ∧
    ¬ WellFormed ((2, [(0, 2)]) : TrackIntervalGraphRecognitionInstance) := by
  unfold WellFormed; decide

/-- A lone continuation bit is a truncated instance encoding. -/
example : trackIntervalGraphRecognitionDec 2 [true] = false := by
  have h : bitDecode (α := TrackIntervalGraphRecognitionInstance) [true] = none := rfl
  simp [trackIntervalGraphRecognitionDec, h]

end MetaMathlibExt.Complexity.NPComplete.TrackIntervalGraphRecognition
