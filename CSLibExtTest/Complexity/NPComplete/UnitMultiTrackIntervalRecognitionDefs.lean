/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import CSLibExt.Complexity.NPComplete.UnitMultiTrackIntervalRecognitionDefs
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith

namespace MetaMathlibExt.Complexity.NPComplete.UnitMultiTrackIntervalRecognition

open MetaMathlibExt.BitstringEncoding (bitDecode bitDecode_bitEncode bitEncode)
open MetaMathlibExt.Complexity.NPComplete.TrackIntervalGraphRecognition
  (TrackIntervalGraphRecognitionInstance Graph WellFormed)

/-- For a fixed `d`, the decision problem accepts an encoded instance exactly when it is well
formed and feasible. -/
private theorem dec_bitEncode (d : ℕ) (i : TrackIntervalGraphRecognitionInstance) :
    unitMultiTrackIntervalRecognitionDec d (bitEncode i) = true ↔
      WellFormed i ∧ UnitMultiTrackIntervalRecognitionFeasible d i := by
  simp [unitMultiTrackIntervalRecognitionDec, bitDecode_bitEncode]

/-- The single edge `0 - 1` on two vertices. -/
private abbrev edge : TrackIntervalGraphRecognitionInstance := (2, [(0, 1)])

/-- The two vertices of `edge` are adjacent. -/
private theorem edge_adj : (Graph edge).Adj 0 1 := by
  simp [Graph, Cslib.Complexity.Karp.edgeGraph]

/-- One track suffices: the unit intervals `[0, 1]` and `[1, 2]` meet at `1`. -/
private theorem edge_one_track : UnitMultiTrackIntervalRecognitionFeasible 1 edge := by
  refine ⟨fun v _ => (v : ℝ), fun u v huv => ?_⟩
  fin_cases u <;> fin_cases v
  · exact absurd rfl huv
  · exact iff_of_true edge_adj ⟨0, 1, by norm_num⟩
  · exact iff_of_true edge_adj.symm ⟨0, 1, by norm_num⟩
  · exact absurd rfl huv

/-- The decision problem with one track accepts the encoding of `edge`. -/
example : unitMultiTrackIntervalRecognitionDec 1 (bitEncode edge) = true :=
  (dec_bitEncode 1 _).2 ⟨by unfold WellFormed; decide, edge_one_track⟩

/-- With no tracks no two vertices are adjacent, so the well-formed `edge` is rejected. -/
example : WellFormed edge ∧ unitMultiTrackIntervalRecognitionDec 0 (bitEncode edge) = false := by
  have hf : ¬ UnitMultiTrackIntervalRecognitionFeasible 0 edge := by
    rintro ⟨l, h⟩
    obtain ⟨j, -⟩ := (h 0 1 (by decide)).1 edge_adj
    exact j.elim0
  exact ⟨by unfold WellFormed; decide, by
    simp [unitMultiTrackIntervalRecognitionDec, bitDecode_bitEncode, hf]⟩

/-- Intervals have length exactly `1`: unit intervals starting at `0` and `2` are disjoint, so
they give two non-adjacent vertices. -/
example : UnitMultiTrackIntervalRecognitionFeasible 1 (2, []) := by
  refine ⟨fun v _ => 2 * (v : ℝ), fun u v huv => ?_⟩
  refine iff_of_false (by simp [Graph, Cslib.Complexity.Karp.edgeGraph]) ?_
  rintro ⟨j, x, ⟨h1, h2⟩, h3, h4⟩
  have hu := u.isLt
  have hv := v.isLt
  have hne : (u : ℕ) ≠ v := fun h => huv (Fin.ext h)
  have key : (u : ℝ) ≤ (v : ℝ) + 1 / 2 ∧ (v : ℝ) ≤ (u : ℝ) + 1 / 2 := by
    dsimp only at h1 h2 h3 h4
    constructor <;> linarith
  have h1' : (u : ℕ) ≤ v := by
    have := key.1
    have : (u : ℝ) < (v : ℝ) + 1 := by linarith
    exact_mod_cast Nat.lt_succ_iff.mp (by exact_mod_cast this)
  have h2' : (v : ℕ) ≤ u := by
    have := key.2
    have : (v : ℝ) < (u : ℝ) + 1 := by linarith
    exact_mod_cast Nat.lt_succ_iff.mp (by exact_mod_cast this)
  omega

/-- Malformed: a self-loop. Its graph, one vertex, is a unit interval graph on any number of
tracks, so `WellFormed` is what rejects the instance. -/
example : UnitMultiTrackIntervalRecognitionFeasible 1 (1, [(0, 0)]) ∧
    unitMultiTrackIntervalRecognitionDec 1
      (bitEncode ((1, [(0, 0)]) : TrackIntervalGraphRecognitionInstance)) = false := by
  have hw : ¬ WellFormed ((1, [(0, 0)]) : TrackIntervalGraphRecognitionInstance) := by
    unfold WellFormed; decide
  refine ⟨⟨fun _ _ => 0, fun u v huv => absurd (Subsingleton.elim (α := Fin 1) u v) huv⟩, ?_⟩
  simp [unitMultiTrackIntervalRecognitionDec, bitDecode_bitEncode, hw]

/-- A lone continuation bit is a truncated instance encoding. -/
example : unitMultiTrackIntervalRecognitionDec 2 [true] = false := by
  have h : bitDecode (α := TrackIntervalGraphRecognitionInstance) [true] = none := rfl
  simp [unitMultiTrackIntervalRecognitionDec, h]

end MetaMathlibExt.Complexity.NPComplete.UnitMultiTrackIntervalRecognition
