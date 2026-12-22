/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Algorithms.Lean.Graph.TreeVertexIntegrity.Forest
import Mathlib.Tactic.Tauto

/-!
# Reattaching a peeled leaf

Leaf peeling can construct a rooted forest without requiring the caller to supply a root,
a parent map or a tree decomposition. Reattaching to an interior vertex neither changes
the forest roots nor inserts any edge other than the original leaf edge.
-/

public section

namespace Cslib.Algorithms.Lean.TreeVertexIntegrity.Forest

open Finset SimpleGraph

variable {α : Type*} [DecidableEq α]

/-- **Reattach a leaf at its parent.** Find the parent label in a rooted forest and
add a singleton to its children. This leaves the forest alone when the parent is absent.

Source: structural construction here for trees in the vertex-integrity problem of
Drange et al., [§1, p. 2](https://arxiv.org/pdf/1403.6331v2#page=2). -/
@[expose] def hang (p v : α) : Forest α → Forest α
  | .empty => .empty
  | .join A B => .join (hang p v A) (hang p v B)
  | .plant x F => if x = p then .plant x (.join F (.plant v .empty)) else .plant x (hang p v F)

private theorem absent {p v : α} (F : Forest α) (h : p ∉ F.verts) : hang p v F = F := by
  induction F with
  | empty => rfl
  | join A B ia ib => simp only [verts,mem_union,not_or] at h; simp [hang,ia h.1,ib h.2]
  | plant x F ih => simp only [verts,mem_insert,not_or] at h; simp [hang,Ne.symm h.1,ih h.2]

/-- **The single original attachment edge.** Its orientation is immaterial.

Source: graph encoding here for Drange et al., [§1](https://arxiv.org/pdf/1403.6331v2#page=2). -/
@[expose] def leafEdge (p v : α) := SimpleGraph.fromRel fun (x y : α) => x = p ∧ y = v

/-- **Leaf attachment preserves the original edges.** With an existing parent and a
fresh leaf, the new forest is valid, has exactly one new vertex, and its graph is the
supremum of the old graph with the specified edge. Its root labels are unchanged.

Source: verification here for the tree representation used with Drange et al.,
[§1](https://arxiv.org/pdf/1403.6331v2#page=2). -/
theorem hang_spec {F : Forest α} (ok : F.Valid) {p v : α} (hp : p ∈ F.verts) (fresh : v ∉ F.verts) :
    (hang p v F).Valid ∧ (hang p v F).verts = insert v F.verts ∧
      (hang p v F).roots = F.roots ∧ (hang p v F).graph = F.graph ⊔ leafEdge p v := by
  induction F with
  | empty => cases hp
  | join A B ia ib =>
    obtain ⟨va,vb,dis⟩ := ok; simp only [verts,mem_union,not_or] at fresh
    rcases mem_union.mp hp with atA | atB
    · have out := disjoint_left.mp dis atA
      obtain ⟨valid,new,keep,edge⟩ := ia va atA fresh.1
      rw [hang,absent B out]; refine ⟨⟨valid,vb,?_⟩,?_,?_,?_⟩
      · rw [new]; exact disjoint_insert_left.mpr ⟨fresh.2,dis⟩
      · simp [verts,new]
      · simp [roots,keep]
      · simp [graph,edge,sup_assoc,sup_comm,sup_left_comm]
    · have out := disjoint_left.mp dis.symm atB
      obtain ⟨valid,new,keep,edge⟩ := ib vb atB fresh.2
      rw [hang,absent A out]; refine ⟨⟨va,valid,?_⟩,?_,?_,?_⟩
      · rw [new]; exact disjoint_insert_right.mpr ⟨fresh.1,dis⟩
      · simp [verts,new]
      · simp [roots,keep]
      · simp [graph,edge,sup_assoc]
  | plant x F ih =>
    obtain ⟨vf,old⟩ := ok; simp only [verts,mem_insert,not_or] at fresh
    by_cases eq : x = p
    · subst x; simp only [hang,ite_true]
      refine ⟨?_,?_,rfl,?_⟩
      · simp [Valid,verts,vf,old,Ne.symm fresh.1,fresh.2]
      · ext a; simp [verts]; tauto
      · ext a b; simp [graph,roots,leafEdge]; tauto
    · obtain ⟨valid,new,keep,edge⟩ := ih vf ((mem_insert.mp hp).resolve_left (Ne.symm eq)) fresh.2
      simp only [hang,ite_eq_right eq]; refine ⟨⟨valid,?_⟩,?_,rfl,?_⟩
      · rw [new]; simp [old,Ne.symm fresh.1]
      · simp [verts,new,insert_comm]
      · simp only [graph,edge,keep]; ac_rfl

end Cslib.Algorithms.Lean.TreeVertexIntegrity.Forest
