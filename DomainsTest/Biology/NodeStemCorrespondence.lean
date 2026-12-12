/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import Domains.Biology.NodeStemCorrespondence

/-!
# Tests for node-based and stem-based tree correspondence

A four-node tree rooted at label `3` exercises a polytomy, both algorithms, edge-label
bijectivity, a connected selection omitting one leaf, whole-tree and leaf clades, and
disconnected leaves.
The branching counterexample also yields a nonempty edge-label set that is neither a
node subtree nor a node clade.

Source: J. Martin, D. Blackburn and E. O. Wiley, "Are node-based and stem-based clades
equivalent? Insights from graph theory", PLoS Currents Tree of Life (2010), Algorithms A and B,
Theorem 1 and the discussion of monophyly, https://doi.org/10.1371/currents.RRN1196.
-/

namespace DomainsTest.Biology.NodeStemCorrespondence

open WantedExt.Biology.NodeStemCorrespondenceWanted

private def star : NodeTree 4 where
  graph := ⟨fun v w => v = 2 ∧ w ≠ 2⟩
  root := 2
  no_parent := by intro v h; exact h.2 rfl
  unique_parent := by intro v hv; exact ⟨2, ⟨rfl, hv⟩, fun _ h => h.1⟩
  reachable := by
    intro v
    by_cases h : v = 2
    · subst v; exact .refl
    · exact .single ⟨rfl, h⟩

example : ∃ U : StemTree 4, AlgorithmA star U ∧ AlgorithmB U star ∧
    Function.Bijective (edgeLabel U) ∧
    U.graph.Adj (some 2) (some 0) ∧ U.graph.Adj (some 2) (some 1) ∧
    U.graph.Adj (some 2) (some 3) ∧
    IsPlantedSubtreeEdges U {v | v = 2 ∨ v = 0 ∨ v = 1} ∧
    stemClade U 2 = Set.univ ∧ stemClade U 0 = {0} ∧ IsStemClade U Set.univ := by
  obtain ⟨e, hA, hB, hLabel, hSub, hClade, hMono⟩ := nodeStemCorrespondence.1 4
  have hwhole : nodeClade star 2 = Set.univ := by
    ext w
    exact ⟨fun _ => trivial, fun _ => star.reachable w⟩
  have hleaf : nodeClade star 0 = {0} := by
    ext w
    exact Relation.reflTransGen_iff_eq (fun _ h => (by decide : (0 : Fin 4) ≠ 2) h.1)
  refine ⟨e star, hA star, by simpa using hB (e star), hLabel _,
    (hA star).2 2 0 |>.mpr ⟨rfl, by decide⟩,
    (hA star).2 2 1 |>.mpr ⟨rfl, by decide⟩,
    (hA star).2 2 3 |>.mpr ⟨rfl, by decide⟩, ?_,
    (hClade star 2).symm.trans hwhole, (hClade star 0).symm.trans hleaf, ?_⟩
  · apply (hSub star _).mp
    refine ⟨2, Or.inl rfl, ?_⟩
    intro w hw
    by_cases h : w = 2
    · subst w; exact .refl
    · exact .single ⟨Or.inl rfl, hw, rfl, h⟩
  · exact (hMono star Set.univ).mp ⟨2, hwhole.symm⟩

example : ∃ U : StemTree 4, AlgorithmA star U ∧
    ¬ IsPlantedSubtreeEdges U {0, 1} ∧ ¬ IsStemClade U {0, 1} := by
  obtain ⟨e, hA, _, _, hSub, _, hMono⟩ := nodeStemCorrespondence.1 4
  have hleaf (v : Fin 4) (hv : v ∈ ({0, 1} : Set (Fin 4))) (w : Fin 4) :
      Relation.ReflTransGen star.graph.Adj v w ↔ w = v := by
    apply Relation.reflTransGen_iff_eq
    intro z hz
    have hv2 : v ≠ 2 := by
      simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hv
      rcases hv with rfl | rfl <;> decide
    exact hv2 hz.1
  refine ⟨e star, hA star, ?_, ?_⟩
  · intro h
    obtain ⟨v, hv, hp⟩ := (hSub star _).mpr h
    have h₀ : (0 : Fin 4) = v := (hleaf v hv 0).mp
      (Relation.ReflTransGen.mono (fun _ _ h => h.2.2) v 0 (hp 0 (by simp)))
    have h₁ : (1 : Fin 4) = v := (hleaf v hv 1).mp
      (Relation.ReflTransGen.mono (fun _ _ h => h.2.2) v 1 (hp 1 (by simp)))
    exact (by decide : (0 : Fin 4) ≠ 1) (h₀.trans h₁.symm)
  · intro h
    obtain ⟨v, hv⟩ := (hMono star _).mpr h
    have hmem : v ∈ ({0, 1} : Set (Fin 4)) := by
      rw [hv]
      exact Relation.ReflTransGen.refl
    have h₀ : (0 : Fin 4) = v := (hleaf v hmem 0).mp (by
      change (0 : Fin 4) ∈ nodeClade star v
      rw [← hv]
      simp)
    have h₁ : (1 : Fin 4) = v := (hleaf v hmem 1).mp (by
      change (1 : Fin 4) ∈ nodeClade star v
      rw [← hv]
      simp)
    exact (by decide : (0 : Fin 4) ≠ 1) (h₀.trans h₁.symm)

example : ∃ T : NodeTree 3, ∃ S : Set (Fin 3),
    S.Nonempty ∧ ¬ IsNodeSubtree T S ∧ ¬ IsNodeClade T S := by
  obtain ⟨T, U, _, v, a, _, _, ha, _, hSub, hClade⟩ := nodeStemCorrespondence.2
  exact ⟨T, vertexCladeEdges U (some v),
    ⟨a, Relation.TransGen.single ha⟩, hSub, hClade⟩

end DomainsTest.Biology.NodeStemCorrespondence
