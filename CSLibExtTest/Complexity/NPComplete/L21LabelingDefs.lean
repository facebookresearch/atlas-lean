/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import CSLibExt.Complexity.NPComplete.L21LabelingDefs
import Mathlib.Tactic.FinCases
import Mathlib.Data.Fin.VecNotation
import Mathlib.Tactic.IntervalCases

namespace MetaMathlibExt.Complexity.NPComplete.L21Labeling

open MetaMathlibExt.BitstringEncoding (bitDecode bitDecode_bitEncode bitEncode)

/-- On a decoded instance the decision problem is well-formedness and feasibility. -/
example (i : L21LabelingInstance) :
    l21LabelingDec (bitEncode i) = true ↔ WellFormed i ∧ L21LabelingFeasible i := by
  simp [l21LabelingDec, bitDecode_bitEncode]

/-- Adjacency in the graph of an instance is membership of either orientation. -/
private theorem graph_adj (i : L21LabelingInstance) (u v : Fin i.1) :
    (Graph i).Adj u v ↔ u ≠ v ∧ (((u : ℕ), (v : ℕ)) ∈ i.2.1 ∨ ((v : ℕ), (u : ℕ)) ∈ i.2.1) :=
  SimpleGraph.fromRel_adj _ _ _

/-- One edge with span bound `K`. -/
private abbrev edge (K : ℕ) : L21LabelingInstance := (2, [(0, 1)], K)

/-- Two vertices are at distance at most one in the edge, so no pair is at distance two. -/
private theorem edge_dist_zero (x y : Fin 2) : (Graph (edge 0)).dist x y ≠ 2 := by
  by_cases h : x = y
  · rw [h, SimpleGraph.dist_self]
    decide
  · have hadj : (Graph (edge 0)).Adj x y := by
      rw [graph_adj]
      fin_cases x <;> fin_cases y <;> simp_all
    rw [SimpleGraph.dist_eq_one_iff_adj.mpr hadj]
    decide

/-- The graph of the edge does not depend on the span bound. -/
private theorem edge_dist (K : ℕ) (x y : Fin 2) : (Graph (edge K)).dist x y ≠ 2 :=
  edge_dist_zero x y

/-- The labels `0, 2` on the edge are two apart within span `2`: the decision problem accepts. -/
example : l21LabelingDec (bitEncode (edge 2)) = true := by
  have hw : WellFormed (edge 2) := by unfold WellFormed; decide
  have hf : L21LabelingFeasible (edge 2) := by
    refine ⟨![0, 2], fun v => by fin_cases v <;> simp, fun x y h => ?_,
      fun x y h => absurd h (edge_dist 2 x y)⟩
    rw [graph_adj] at h
    fin_cases x <;> fin_cases y <;> simp_all
  simp [l21LabelingDec, bitDecode_bitEncode, hw, hf]

/-- Labels in `{0, 1}` cannot be two apart: the decision problem rejects span `1`. -/
example : WellFormed (edge 1) ∧ l21LabelingDec (bitEncode (edge 1)) = false := by
  have hf : ¬ L21LabelingFeasible (edge 1) := by
    rintro ⟨f, hb, hadj, -⟩
    have h := hadj 0 1 ((graph_adj _ _ _).2 (by decide))
    have h0 : f 0 ≤ 1 := hb 0
    have h1 : f 1 ≤ 1 := hb 1
    rcases abs_cases ((f 0 : ℤ) - f 1) with ⟨e, -⟩ | ⟨e, -⟩ <;> omega
  exact ⟨by unfold WellFormed; decide, by simp [l21LabelingDec, bitDecode_bitEncode, hf]⟩

/-- The path `0 - 1 - 2` with span bound `K`. -/
private abbrev path (K : ℕ) : L21LabelingInstance := (3, [(0, 1), (1, 2)], K)

/-- The distances in the path: `0` and `2` are at distance two, the other pairs at most one. -/
private theorem path_dist_zero : (Graph (path 0)).dist 0 2 = 2 ∧
    (Graph (path 0)).dist 0 1 = 1 ∧ (Graph (path 0)).dist 1 2 = 1 := by
  have a01 : (Graph (path 0)).Adj 0 1 := (graph_adj _ _ _).2 (by decide)
  have a12 : (Graph (path 0)).Adj 1 2 := (graph_adj _ _ _).2 (by decide)
  refine ⟨le_antisymm ((SimpleGraph.dist_le (.cons a01 (.cons a12 .nil))).trans (by simp)) ?_,
    SimpleGraph.dist_eq_one_iff_adj.mpr a01, SimpleGraph.dist_eq_one_iff_adj.mpr a12⟩
  by_contra h
  interval_cases hd : (Graph (path 0)).dist 0 2
  · exact absurd ((a01.reachable.trans a12.reachable).dist_eq_zero_iff.mp hd) (by decide)
  · exact absurd (SimpleGraph.dist_eq_one_iff_adj.mp hd) (by rw [graph_adj]; decide)

/-- The graph of the path does not depend on the span bound. -/
private theorem path_dist (K : ℕ) : (Graph (path K)).dist 0 2 = 2 ∧
    (Graph (path K)).dist 0 1 = 1 ∧ (Graph (path K)).dist 1 2 = 1 :=
  path_dist_zero

/-- The labels `1, 3, 0` are two apart on edges and differ at distance two: span `3` is accepted. -/
example : l21LabelingDec (bitEncode (path 3)) = true := by
  have hw : WellFormed (path 3) := by unfold WellFormed; decide
  obtain ⟨d02, d01, d12⟩ := path_dist 3
  have d20 : (Graph (path 3)).dist 2 0 = 2 := by rw [SimpleGraph.dist_comm]; exact d02
  have d10 : (Graph (path 3)).dist 1 0 = 1 := by rw [SimpleGraph.dist_comm]; exact d01
  have d21 : (Graph (path 3)).dist 2 1 = 1 := by rw [SimpleGraph.dist_comm]; exact d12
  have hf : L21LabelingFeasible (path 3) := by
    refine ⟨![1, 3, 0], fun v => by fin_cases v <;> simp, fun x y h => ?_, fun x y h => ?_⟩
    · rw [graph_adj] at h
      fin_cases x <;> fin_cases y <;> simp_all
    · fin_cases x <;> fin_cases y <;> simp_all <;> decide
  simp [l21LabelingDec, bitDecode_bitEncode, hw, hf]

/-- Within span `2` both edges need the labels `{0, 2}`, which repeats a label at distance two:
the decision problem rejects. Without the distance-two condition, `0, 2, 0` would do. -/
example : WellFormed (path 2) ∧ l21LabelingDec (bitEncode (path 2)) = false := by
  have hf : ¬ L21LabelingFeasible (path 2) := by
    rintro ⟨f, hb, hadj, hd⟩
    have h01 := hadj 0 1 ((graph_adj _ _ _).2 (by decide))
    have h12 := hadj 1 2 ((graph_adj _ _ _).2 (by decide))
    have h02 := hd 0 2 (path_dist 2).1
    have b0 : f 0 ≤ 2 := hb 0
    have b1 : f 1 ≤ 2 := hb 1
    have b2 : f 2 ≤ 2 := hb 2
    rcases abs_cases ((f 0 : ℤ) - f 1) with ⟨e₁, -⟩ | ⟨e₁, -⟩ <;>
      rcases abs_cases ((f 1 : ℤ) - f 2) with ⟨e₂, -⟩ | ⟨e₂, -⟩ <;>
      rcases abs_cases ((f 0 : ℤ) - f 2) with ⟨e₃, -⟩ | ⟨e₃, -⟩ <;> omega
  exact ⟨by unfold WellFormed; decide, by simp [l21LabelingDec, bitDecode_bitEncode, hf]⟩

/-- The empty graph has the empty labelling, but it needs a vertex. -/
example : L21LabelingFeasible ((0, [], 1) : L21LabelingInstance) ∧ ¬ WellFormed ((0, [],
    1) : L21LabelingInstance) :=
  ⟨⟨fun v => v.elim0, fun v => v.elim0, fun x => x.elim0, fun x => x.elim0⟩,
    by unfold WellFormed; decide⟩

/-- A single vertex is labelled `0` within span `0`, but the span bound must be positive. -/
example : L21LabelingFeasible ((1, [], 0) : L21LabelingInstance) ∧ ¬ WellFormed ((1, [],
    0) : L21LabelingInstance) :=
  ⟨⟨fun _ => 0, fun _ => le_rfl, fun x y h => by simp [graph_adj] at h, fun x y h => by
    rw [Subsingleton.elim x y, SimpleGraph.dist_self] at h
    exact absurd h (by decide)⟩, by unfold WellFormed; decide⟩

/-- A lone continuation bit decodes to no instance and is rejected. -/
example : l21LabelingDec [true] = false := by
  have h : bitDecode (α := L21LabelingInstance) [true] = none := rfl
  simp [l21LabelingDec, h]

end MetaMathlibExt.Complexity.NPComplete.L21Labeling
