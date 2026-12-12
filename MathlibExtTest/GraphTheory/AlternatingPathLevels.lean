/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.GraphTheory.AlternatingPathLevels
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.NormNum

open SimpleGraph MathlibExt.Combinatorics.Matching MetaMathlibExt

namespace AlternatingPathLevelsTest

-- The triangle with only 1--2 matched. Both endpoints have two different finite levels,
-- yet there is only one free vertex and therefore no augmenting path.
private abbrev triangle := (⊤ : SimpleGraph (Fin 3))
private abbrev M := triangle.subgraphOfAdj (by decide : triangle.Adj 1 2)

private instance : DecidableRel M.Adj := fun a b ↦
  decidable_of_iff (s(1, 2) = s(a, b)) (iff_of_eq (subgraphOfAdj_adj ..)).symm

private theorem free0 : (0 : Fin 3) ∉ M.verts := by rw [subgraphOfAdj_verts]; decide

private theorem matching : M.IsMatching := Subgraph.IsMatching.subgraphOfAdj _

private theorem odd_one (v : Fin 3) (hv : v ≠ 0) : alternatingLevel M true v = 1 := by
  apply le_antisymm
  · apply (alternatingLevel_le_nat_iff M true v 1).mpr
    let h : triangle.Adj 0 v := hv.symm
    let p := Walk.cons h Walk.nil
    refine ⟨0, p, ⟨free0, (Path.singleton h).prop, ?_⟩, rfl, by decide +revert⟩
    intro i hi
    have eq : i = 0 := by simpa [p] using hi
    subst i
    have notEdge : s(0, v) ∉ M.edgeSet := fun he ↦ free0 (M.edge_vert he)
    exact iff_of_false notEdge (by decide)
  · apply Order.one_le_iff_ne_zero.mpr
    intro h
    obtain ⟨s, p, _, odd, hz⟩ := (alternatingLevel_le_nat_iff M true v 0).mp h.le
    change p.length % 2 = 1 at odd; omega

example : alternatingLevel M false 1 = 2 ∧ vertexTenacity M 1 = 3 ∧
    vertexTenacity M 2 = edgeTenacity M 1 2 := by
  have H := matched_edge_levels_and_tenacity M matching (by decide : M.Adj 1 2)
  have h₁ := odd_one 1 (by decide)
  have h₂ := odd_one 2 (by decide)
  refine ⟨?_, ?_, H.2.2.2⟩ <;> simp only [vertexTenacity, H.2.1, h₁, h₂] <;> rfl

example : IsAlternatingBridge M 1 2 := by
  have inner (v : Fin 3) (hv : v ≠ 0) (he : alternatingLevel M false v = 2) :
      ¬ HasMinLevelParity M v false := by
    rintro ⟨n, hn, hb⟩
    simp [alternatingLevelRange, odd_one v hv, he] at hn
    have : n = 1 := ENat.natCast_inj.mp hn.symm
    subst n; exact (by decide : ¬ 1 % 2 = false.toNat) hb
  have H := matched_edge_levels_and_tenacity M matching (by decide : M.Adj 1 2)
  refine ⟨by decide, ?_⟩
  rintro (h | h)
  · exact inner 2 (by decide) (by rw [H.1, odd_one 1 (by decide)]; rfl)
      ((levelPredecessor_parity M h).1.mp (by decide))
  · exact inner 1 (by decide) (by rw [H.2.1, odd_one 2 (by decide)]; rfl)
      ((levelPredecessor_parity M h).1.mp (by decide))

example : alternatingLevel M false 0 = 0 ∧ vertexTenacity M 0 = ⊤ := by
  classical
  obtain ⟨hz, ht⟩ := (free_tenacity_shortest_augmenting M matching).1 0 free0
  refine ⟨hz, ht.trans ?_⟩
  apply top_unique; apply le_iInf; intro s; apply le_iInf; intro p; apply le_iInf; intro aug
  have covered := aug.2.2.1
  have he : s(1, 2) ∈ M.edgeSet.toFinset := Set.mem_toFinset.mpr (by decide : M.Adj 1 2)
  fin_cases s
  · exact (aug.1 rfl).elim
  · exact (covered _ he (by simp)).elim
  · exact (covered _ he (by simp)).elim

-- In contrast, the empty matching on a single edge has an augmenting path of length one.
example : let G := (⊤ : SimpleGraph Bool)
    let N := (⊥ : G.Subgraph)
    (⨅ (v : Bool) (_ : v ∉ N.verts), vertexTenacity N v) = 1 := by
  classical
  intro G N
  have hm : N.IsMatching := fun _ h ↦ False.elim h
  have noEdges : N.edgeSet.toFinset = ∅ := by simp [N]
  have eq := (free_tenacity_shortest_augmenting N hm).2
  rw [noEdges] at eq
  rw [← eq]
  apply le_antisymm
  · let h : G.Adj false true := by decide
    let p := Walk.cons h Walk.nil
    have aug : IsAugmentingWalk ∅ p := by
      refine ⟨by decide, (Path.singleton h).prop.support_nodup, by simp, by simp, ?_, by simp [p]⟩
      simp [p]
    exact iInf_le_of_le true (iInf_le_of_le false (iInf_le_of_le p (iInf_le_of_le aug (by rfl))))
  · apply le_iInf; intro v; apply le_iInf; intro s; apply le_iInf; intro p; apply le_iInf; intro aug
    exact_mod_cast aug.2.2.2.2.2

end AlternatingPathLevelsTest
