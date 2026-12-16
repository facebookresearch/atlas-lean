/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Combinatorics.SimpleGraph.BlockGraph

open SimpleGraph

-- An isolated singleton is a block, not a cut vertex.
example : (⊥ : SimpleGraph Unit).IsBlockSet Set.univ ∧ ¬ (⊥ : SimpleGraph Unit).IsCutVertex () := by
  constructor
  · exact ⟨⟨Set.univ_nonempty, fun _ _ => Preconnected.of_subsingleton⟩, fun _ _ _ =>
      Set.subset_univ _⟩
  · rintro ⟨x, _, _, _⟩
    exact x.property (Subsingleton.elim _ _)

-- Both ends of the two-vertex path lie in its single, bridge block.
example : (pathGraph 2).IsBlockSet Set.univ := by
  have e : (pathGraph 2).Adj 0 1 := pathGraph_adj.mpr (Or.inl rfl)
  obtain ⟨B, ⟨hB, hx, hy⟩, _⟩ := e.existsUnique_blockSet
  have he : B = Set.univ := Set.eq_univ_of_forall fun v => by
    rcases (show v = 0 ∨ v = 1 by omega) with rfl | rfl <;> assumption
  exact he ▸ hB

-- On the three-vertex path deleting the middle vertex isolates its two neighbours.
private lemma middleCut : (pathGraph 3).IsCutVertex 1 := by
  let s : Set (Fin 3) := {1}ᶜ
  have hempty : (pathGraph 3).induce s = ⊥ := by
    ext x y
    simp only [induce_adj, pathGraph_adj, bot_adj, iff_false]
    have hx : x.val ≠ 1 := x.property
    have hy : y.val ≠ 1 := y.property
    omega
  let x : s := ⟨0, by decide⟩
  let y : s := ⟨2, by decide⟩
  refine ⟨x, y, preconnected_pathGraph 3 _ _, ?_⟩
  change ¬ ((pathGraph 3).induce s).Reachable x y
  rw [hempty, reachable_bot]
  exact fun h => (by decide : (0 : Fin 3) ≠ 2) (congrArg Subtype.val h)

example : ∃ B : {S // (pathGraph 3).IsBlockSet S},
    (pathGraph 3).blockCutGraph.Adj (.inl ⟨1, middleCut⟩) (.inr B) := by
  have e : (pathGraph 3).Adj 0 1 := pathGraph_adj.mpr (Or.inl rfl)
  obtain ⟨B, ⟨hB, _, hv⟩, _⟩ := e.existsUnique_blockSet
  exact ⟨⟨B, hB⟩, hv⟩

example : (pathGraph 3).blockCutGraph.IsTree :=
  (connected_pathGraph_add_one 2).isTree_blockCutGraph

-- By the walk criterion: every walk from `0` to `2` on the three-vertex path takes the edge to
-- `1` first, so `1` is a cut vertex.
example : (pathGraph 3).IsCutVertex 1 := by
  refine isCutVertex_iff_exists_forall_mem_support.mpr
    ⟨0, 2, by decide, by decide, by decide, preconnected_pathGraph 3 0 2, fun p => ?_⟩
  have hadj := pathGraph_adj.mp (p.adj_snd (Walk.not_nil_of_ne (by decide)))
  have h1 : p.snd = 1 := Fin.ext (by simp at hadj; omega)
  exact h1 ▸ p.getVert_mem_support 1

-- In the triangle two vertices other than `a` are joined by an edge, a walk that avoids `a`, so
-- no vertex is a cut vertex.
example (a : Fin 3) : ¬ (⊤ : SimpleGraph (Fin 3)).IsCutVertex a := by
  rw [isCutVertex_iff_exists_forall_mem_support]
  rintro ⟨v, w, hvw, hva, hwa, -, hall⟩
  have h := hall ((top_adj v w).mpr hvw).toWalk
  simp only [Adj.toWalk, Walk.support_cons, Walk.support_nil, List.mem_cons, List.not_mem_nil,
    or_false] at h
  exact h.elim (fun h => hva h.symm) (fun h => hwa h.symm)
