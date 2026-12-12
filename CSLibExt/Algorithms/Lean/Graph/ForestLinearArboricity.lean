/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Combinatorics.SimpleGraph.ForestLinearArboricity
public import CSLibExt.Complexity.NPComplete.LinearArboricityTwoRecognitionDefs

/-! # Linear arboricity two on decoded forest instances -/

@[expose] public section

namespace MetaMathlibExt.Complexity.NPComplete.LinearArboricityTwoRecognition

open SimpleGraph

/-- **Two indexed classes give the existing two-forest feasibility predicate.** Edge
uniqueness in the indexed partition is equivalent to edge-disjointness of the two
spanning subgraphs together with the requirement that their union be the input graph.
This equivalence applies to any instance graph, even one containing cycles.

Source: Chen, Hao and Yu, [§1, p. 1](https://arxiv.org/pdf/2207.07169v1#page=1), for edge
partitions into linear forests. The equivalence of the Lean representations is proved here. -/
theorem feasible_iff_two_classes (a : LinearArboricityTwoRecognitionInstance) :
    LinearArboricityTwoRecognitionFeasible a ↔
      ∃ F : Fin 2 → SimpleGraph (Fin a.1), (Graph a).IsLinearForestPartition F := by
  classical
  constructor
  · rintro ⟨A,B,dis,eq,ha,hb⟩
    let F (i : Fin 2) := if i = 0 then A else B
    have f0 : F 0 = A := by simp [F]
    have f1 : F 1 = B := by simp [F]
    refine ⟨F, ⟨?_, ?_, ?_⟩⟩
    · exact Fin.forall_fin_two.mpr ⟨f0 ▸ ha, f1 ▸ hb⟩
    · rw [← eq]; exact Fin.forall_fin_two.mpr ⟨f0 ▸ le_sup_left, f1 ▸ le_sup_right⟩
    · intro x y xy; rw [← eq, sup_adj] at xy
      rcases xy with hit | hit
      · refine ⟨0, by simpa [F] using hit, ?_⟩
        intro i hi
        rcases (by decide : ∀ i : Fin 2, i = 0 ∨ i = 1) i with rfl | rfl
        · rfl
        · have other : B.Adj x y := by simpa [F] using hi
          exact ((disjoint_iff_inf_le.mp dis) (show (A ⊓ B).Adj x y from ⟨hit,other⟩)).elim
      · refine ⟨1, by simpa [F] using hit, ?_⟩
        intro i hi
        rcases (by decide : ∀ i : Fin 2, i = 0 ∨ i = 1) i with rfl | rfl
        · have other : A.Adj x y := by simpa [F] using hi
          exact ((disjoint_iff_inf_le.mp dis) (show (A ⊓ B).Adj x y from ⟨other,hit⟩)).elim
        · rfl
  · rintro ⟨F,h⟩
    refine ⟨F 0, F 1, disjoint_iff_inf_le.mpr ?_, le_antisymm (sup_le (h.sub 0) (h.sub 1)) ?_,
      h.linear 0, h.linear 1⟩
    · intro x y both
      have dup := (h.uniqueClass (h.sub 0 both.1)).unique both.1 both.2
      exact (by decide : (0 : Fin 2) ≠ 1) dup
    · intro x y xy
      obtain ⟨i, hit, _⟩ := h.uniqueClass xy
      rcases (by decide : ∀ z : Fin 2, z = 0 ∨ z = 1) i with rfl | rfl
      · exact Or.inl hit
      · exact Or.inr hit

/-- **Two linear forests on forest inputs: degree at most four.** On any edge-list
instance whose decoded graph is acyclic, the existing structural feasibility predicate
holds precisely when every degree is at most four. This does not classify cyclic inputs
or change the separate encoding and well-formedness conditions of the decision language.

Source: Chen, Hao and Yu, [§3, p. 5](https://arxiv.org/pdf/2207.07169v1#page=5), for the
forest formula, specialized here to two classes and the decoded graph. -/
theorem forest_feasible_iff_degree_le_four (a : LinearArboricityTwoRecognitionInstance)
    [DecidableRel (Graph a).Adj] (acyc : (Graph a).IsAcyclic) :
    LinearArboricityTwoRecognitionFeasible a ↔ ∀ v, (Graph a).degree v ≤ 4 := by
  rw [feasible_iff_two_classes, acyc.linearForestPartition_iff]
  exact ⟨fun h v => ((Graph a).degree_le_maxDegree v).trans h,
    (Graph a).maxDegree_le_of_forall_degree_le 4⟩

end MetaMathlibExt.Complexity.NPComplete.LinearArboricityTwoRecognition
