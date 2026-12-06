/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import CSLibExt.Complexity.NPComplete.LinearArboricityTwoRecognitionDefs
import Mathlib.Combinatorics.SimpleGraph.Hasse
import Mathlib.Tactic.FinCases

namespace MetaMathlibExt.Complexity.NPComplete.LinearArboricityTwoRecognition

open MetaMathlibExt.BitstringEncoding (bitDecode bitDecode_bitEncode bitEncode)

/-- The decision problem accepts an encoding exactly when the instance is well formed and
feasible. -/
example (i : LinearArboricityTwoRecognitionInstance) :
    linearArboricityTwoRecognitionDec (bitEncode i) = true ↔
      WellFormed i ∧ LinearArboricityTwoRecognitionFeasible i := by
  simp [linearArboricityTwoRecognitionDec, bitDecode_bitEncode]

/-- Adjacency in the graph of an instance: distinct vertices with the edge listed in either
orientation. -/
private theorem graph_adj (i : LinearArboricityTwoRecognitionInstance) (u v : Fin i.1) :
    (Graph i).Adj u v ↔ u ≠ v ∧ (((u : ℕ), (v : ℕ)) ∈ i.2 ∨ ((v : ℕ), (u : ℕ)) ∈ i.2) := by
  simp [Graph, Cslib.Complexity.Karp.edgeGraph]

/-- Every graph on three vertices has degrees at most `2`. -/
private theorem degree_le_two {V : Type*} [Fintype V] (H : SimpleGraph V) (hV : Fintype.card V = 3)
    (v : V) {_ : Fintype (H.neighborSet v)} : H.degree v ≤ 2 := by
  classical
  have hsub : H.neighborFinset v ⊆ Finset.univ.erase v := fun w hw =>
    Finset.mem_erase.mpr ⟨(H.ne_of_adj ((H.mem_neighborFinset v w).mp hw)).symm,
      Finset.mem_univ _⟩
  have := Finset.card_le_card hsub
  rw [Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_univ, hV,
    SimpleGraph.card_neighborFinset_eq_degree] at this
  exact this

/-- The path `0 - 1 - 2`. -/
private abbrev path3 : LinearArboricityTwoRecognitionInstance := (3, [(0, 1), (1, 2)])

/-- The path `0 - 1 - 2` is Mathlib's `pathGraph 3`, hence acyclic. -/
private theorem path3_isAcyclic : (Graph path3).IsAcyclic := by
  have heq : Graph path3 = SimpleGraph.pathGraph 3 := by
    apply SimpleGraph.ext
    have h : ∀ a b : Fin 3, (Graph path3).Adj a b ↔ (SimpleGraph.pathGraph 3).Adj a b := by
      intro a b
      rw [graph_adj, SimpleGraph.pathGraph_adj]
      fin_cases a <;> fin_cases b <;> decide
    exact funext fun a => funext fun b => propext (h a b)
  rw [heq]
  exact SimpleGraph.isAcyclic_pathGraph 3

/-- The path itself is one linear forest and the empty graph the other. -/
private theorem path3_feasible : LinearArboricityTwoRecognitionFeasible path3 :=
  ⟨Graph path3, ⊥, disjoint_bot_right, sup_bot_eq _,
    ⟨path3_isAcyclic, fun v => degree_le_two _ rfl v⟩,
    ⟨SimpleGraph.isAcyclic_bot, fun v => degree_le_two _ rfl v⟩⟩

/-- The star with centre `0` and five leaves. -/
private abbrev star5 : LinearArboricityTwoRecognitionInstance :=
  (6, [(0, 1), (0, 2), (0, 3), (0, 4), (0, 5)])

open Classical in
/-- The centre of `star5` has degree `5`, but two linear forests give it degree at most
`2 + 2`. -/
private theorem star5_infeasible : ¬ LinearArboricityTwoRecognitionFeasible star5 := by
  rintro ⟨H₁, H₂, -, hsup, ⟨-, h₁⟩, ⟨-, h₂⟩⟩
  have hsub :
      ({1, 2, 3, 4, 5} : Finset (Fin 6)) ⊆ H₁.neighborFinset 0 ∪ H₂.neighborFinset 0 := by
    intro v hv
    have hadj : (H₁ ⊔ H₂).Adj 0 v := by
      rw [hsup, graph_adj]
      simp only [Finset.mem_insert, Finset.mem_singleton] at hv
      rcases hv with rfl | rfl | rfl | rfl | rfl <;> decide
    simp only [Finset.mem_union, SimpleGraph.mem_neighborFinset]
    simpa using hadj
  have hc := (Finset.card_le_card hsub).trans (Finset.card_union_le _ _)
  have e₁ : (H₁.neighborFinset 0).card ≤ 2 := by
    rw [SimpleGraph.card_neighborFinset_eq_degree]; convert h₁ 0
  have e₂ : (H₂.neighborFinset 0).card ≤ 2 := by
    rw [SimpleGraph.card_neighborFinset_eq_degree]; convert h₂ 0
  have h5 : ({1, 2, 3, 4, 5} : Finset (Fin 6)).card = 5 := by decide
  omega

/-- The decision problem accepts the encoding of the path. -/
example : linearArboricityTwoRecognitionDec (bitEncode path3) = true := by
  have hw : WellFormed path3 := by unfold WellFormed; decide
  simp [linearArboricityTwoRecognitionDec, bitDecode_bitEncode, hw, path3_feasible]

/-- It rejects the encoding of the well-formed star `star5`. -/
example : WellFormed star5 ∧ linearArboricityTwoRecognitionDec (bitEncode star5) = false := by
  refine ⟨by unfold WellFormed; decide, ?_⟩
  simp [linearArboricityTwoRecognitionDec, bitDecode_bitEncode, star5_infeasible]

/-- Malformed: a self-loop. The graph drops it, so it is edgeless and the feasibility predicate
alone accepts the instance. -/
example : LinearArboricityTwoRecognitionFeasible (1, [(0, 0)]) ∧
    ¬ WellFormed ((1, [(0, 0)]) : LinearArboricityTwoRecognitionInstance) ∧
    linearArboricityTwoRecognitionDec
      (bitEncode ((1, [(0, 0)]) : LinearArboricityTwoRecognitionInstance)) = false := by
  have hg : Graph (1, [(0, 0)]) = ⊥ := by
    ext u v
    simp [Subsingleton.elim u v]
  have hw : ¬ WellFormed ((1, [(0, 0)]) : LinearArboricityTwoRecognitionInstance) := by
    unfold WellFormed; decide
  refine ⟨⟨⊥, ⊥, disjoint_bot_right, by rw [hg, sup_bot_eq],
    ⟨SimpleGraph.isAcyclic_bot, fun v => by simp⟩,
    ⟨SimpleGraph.isAcyclic_bot, fun v => by simp⟩⟩, hw, ?_⟩
  simp [linearArboricityTwoRecognitionDec, bitDecode_bitEncode, hw]

/-- Malformed: an edge listed in both orientations. -/
example : ¬ WellFormed ((2, [(0, 1), (1, 0)]) : LinearArboricityTwoRecognitionInstance) := by
  unfold WellFormed; decide

/-- Malformed: an endpoint out of range. -/
example : ¬ WellFormed ((2, [(0, 2)]) : LinearArboricityTwoRecognitionInstance) := by
  unfold WellFormed; decide

/-- A lone continuation bit is a truncated instance encoding. -/
example : linearArboricityTwoRecognitionDec [true] = false := by
  have h : bitDecode (α := LinearArboricityTwoRecognitionInstance) [true] = none := rfl
  simp [linearArboricityTwoRecognitionDec, h]

end MetaMathlibExt.Complexity.NPComplete.LinearArboricityTwoRecognition
