/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import CSLibExt.Complexity.NPComplete.PureKDirGraphRecognitionDefs
import Mathlib.Data.Fin.VecNotation
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith

namespace MetaMathlibExt.Complexity.NPComplete.PureKDirGraphRecognition

open MetaMathlibExt.BitstringEncoding (bitDecode bitDecode_bitEncode bitEncode)
open KDirGraphRecognition (KDirGraphRecognitionInstance Graph WellFormed)

/-- On a decoded instance the decision problem is well-formedness and feasibility. -/
example (k : ℕ) (i : KDirGraphRecognitionInstance) :
    pureKDirGraphRecognitionDec k (bitEncode i) = true ↔
      WellFormed i ∧ PureKDirGraphRecognitionFeasible k i := by
  simp [pureKDirGraphRecognitionDec, bitDecode_bitEncode]

/-- The single edge `0 - 1`. -/
private abbrev edge : KDirGraphRecognitionInstance := (2, [(0, 1)])

/-- The two vertices with no edge. -/
private abbrev noEdge : KDirGraphRecognitionInstance := (2, [])

/-- The edge's endpoints are adjacent. -/
private theorem edge_adj : (Graph edge).Adj 0 1 := by
  simp only [Graph, Cslib.Complexity.Karp.edgeGraph, SimpleGraph.fromRel_adj]
  decide

/-- With one slope, the two segments of an edge would need the same slope, so they must be
disjoint, yet adjacency needs them to meet: the well-formed edge is rejected for `k = 1`. -/
example : WellFormed edge ∧ pureKDirGraphRecognitionDec 1 (bitEncode edge) = false := by
  have hf : ¬ PureKDirGraphRecognitionFeasible 1 edge := by
    rintro ⟨s, a, b, c, -, hdis, hadj⟩
    have hne := (hadj 0 1 (by decide)).1 edge_adj
    rw [hdis 0 1 (by decide) (congrArg s (Subsingleton.elim _ _))] at hne
    exact Set.not_nonempty_empty hne
  exact ⟨by unfold WellFormed; decide,
    by simp [pureKDirGraphRecognitionDec, bitDecode_bitEncode, hf]⟩

/-- The edge is a 1-DIR graph (two overlapping horizontal segments), so the parent class
accepts what the purity condition rejects. -/
example : KDirGraphRecognition.KDirGraphRecognitionFeasible 1 edge := by
  have m0 : ((1 : ℝ), (0 : ℝ)) ∈ SimpleGraph.Segment (0, 0) (2, 0) :=
    ⟨1 / 2, by norm_num, by norm_num, by norm_num, by norm_num⟩
  have m1 : ((1 : ℝ), (0 : ℝ)) ∈ SimpleGraph.Segment (1, 0) (3, 0) :=
    ⟨0, by norm_num, by norm_num, by norm_num, by norm_num⟩
  refine ⟨fun _ => 0, ![(0, 0), (1, 0)], ![(2, 0), (3, 0)], fun _ => 0, fun v => ?_, ?_⟩
  · fin_cases v <;> norm_num
  · intro u v huv
    fin_cases u <;> fin_cases v
    · exact absurd rfl huv
    · exact iff_of_true edge_adj ⟨(1, 0), m0, m1⟩
    · exact iff_of_true edge_adj.symm ⟨(1, 0), m1, m0⟩
    · exact absurd rfl huv

/-- A horizontal segment from `(0, 0)` to `(2, 0)` and a segment of slope `1` from `(0, -1)` to
`(2, 1)` cross at `(1, 0)`: the edge is a pure 2-DIR graph and is accepted for `k = 2`. -/
example : pureKDirGraphRecognitionDec 2 (bitEncode edge) = true := by
  have hw : WellFormed edge := by unfold WellFormed; decide
  have m0 : ((1 : ℝ), (0 : ℝ)) ∈ SimpleGraph.Segment (0, 0) (2, 0) :=
    ⟨1 / 2, by norm_num, by norm_num, by norm_num, by norm_num⟩
  have m1 : ((1 : ℝ), (0 : ℝ)) ∈ SimpleGraph.Segment (0, -1) (2, 1) :=
    ⟨1 / 2, by norm_num, by norm_num, by norm_num, by norm_num⟩
  have hf : PureKDirGraphRecognitionFeasible 2 edge := by
    refine ⟨fun j => (j : ℝ), ![(0, 0), (0, -1)], ![(2, 0), (2, 1)], fun v => v, fun v => ?_,
      fun u v huv hs => ?_, fun u v huv => ?_⟩
    · fin_cases v <;> norm_num
    · fin_cases u <;> fin_cases v <;> first | exact absurd rfl huv | norm_num at hs
    · fin_cases u <;> fin_cases v
      · exact absurd rfl huv
      · exact iff_of_true edge_adj ⟨(1, 0), m0, m1⟩
      · exact iff_of_true edge_adj.symm ⟨(1, 0), m1, m0⟩
      · exact absurd rfl huv
  simp [pureKDirGraphRecognitionDec, bitDecode_bitEncode, hw, hf]

/-- Two disjoint horizontal segments represent two non-adjacent vertices with one slope:
accepted for `k = 1`. -/
example : pureKDirGraphRecognitionDec 1 (bitEncode noEdge) = true := by
  have hw : WellFormed noEdge := by unfold WellFormed; decide
  have hdis : SimpleGraph.Segment (0, 0) (1, 0) ∩ SimpleGraph.Segment (2, 0) (3, 0) = ∅ := by
    ext ⟨x, y⟩
    simp only [Set.mem_inter_iff, Set.mem_empty_iff_false, iff_false, not_and]
    rintro ⟨t, -, ht, hx, -⟩ ⟨s, hs, -, hx', -⟩
    simp at hx hx'
    linarith
  have hdis' : SimpleGraph.Segment (2, 0) (3, 0) ∩ SimpleGraph.Segment (0, 0) (1, 0) = ∅ := by
    rw [Set.inter_comm]; exact hdis
  have hno : ∀ u v : Fin 2, ¬ (Graph noEdge).Adj u v := fun u v => by
    simp [Graph, Cslib.Complexity.Karp.edgeGraph]
  have hf : PureKDirGraphRecognitionFeasible 1 noEdge := by
    refine ⟨fun _ => 0, ![(0, 0), (2, 0)], ![(1, 0), (3, 0)], fun _ => 0, fun v => ?_,
      fun u v huv _ => ?_, fun u v huv => ?_⟩
    · fin_cases v <;> norm_num
    · fin_cases u <;> fin_cases v
      · exact absurd rfl huv
      · exact hdis
      · exact hdis'
      · exact absurd rfl huv
    · fin_cases u <;> fin_cases v
      · exact absurd rfl huv
      · exact iff_of_false (hno 0 1) (by rw [Set.not_nonempty_iff_eq_empty]; exact hdis)
      · exact iff_of_false (hno 1 0) (by rw [Set.not_nonempty_iff_eq_empty]; exact hdis')
      · exact absurd rfl huv
  simp [pureKDirGraphRecognitionDec, bitDecode_bitEncode, hw, hf]

/-- A reversed copy of the edge is malformed. -/
example : ¬ WellFormed ((2, [(0, 1), (1, 0)]) : KDirGraphRecognitionInstance) := by
  unfold WellFormed; decide

/-- A lone continuation bit decodes to no instance and is rejected. -/
example (k : ℕ) : pureKDirGraphRecognitionDec k [true] = false := by
  have h : bitDecode (α := KDirGraphRecognitionInstance) [true] = none := rfl
  simp [pureKDirGraphRecognitionDec, h]

end MetaMathlibExt.Complexity.NPComplete.PureKDirGraphRecognition
