/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Combinatorics.SimpleGraph.Acyclic
public import Mathlib.Logic.Function.Iterate

/-!
# Subtree separators in a join tree

Deleting a parent edge separates the descendants on its child side from the parent and
from the other child subtrees. Running intersection therefore controls the attributes
shared across this edge.
-/

public section

namespace Cslib.Databases.AcyclicSchema

open SimpleGraph

variable {N A : Type*} {r : N} {parent : N → N} {children : N → List N}

local notation "Desc" => fun (p : N → N) (s t : N) => ∃ n : ℕ, p^[n] t = s

/-- **A node and its child subtrees cover exactly its descendants.** Descendance is
reachability by zero or more iterates of the parent function, which fixes the root.

Source: Arenas et al., [Chapter 19, Proposition 19.2, p. 161](https://raw.githubusercontent.com/pdm-book/community/main/pdm-public.pdf#page=169),
for splitting a subtree into its root and child subtrees. -/
theorem desc_iff_eq_or_exists_child (hRoot : parent r = r)
    (hChildren : ∀ s t, t ∈ children s ↔ t ≠ r ∧ parent t = s) {s t : N} :
    Desc parent s t ↔ t = s ∨ ∃ c ∈ children s, Desc parent c t := by
  constructor
  · rintro ⟨n, rfl⟩
    induction n with
    | zero => exact Or.inl rfl
    | succ n ih =>
      rw [Function.iterate_succ_apply']
      by_cases h : parent^[n] t = r
      · simpa only [h, hRoot] using ih
      · exact Or.inr ⟨_, (hChildren _ _).2 ⟨h, rfl⟩, n, rfl⟩
  · rintro (rfl | ⟨c, hc, n, hn⟩)
    · exact ⟨0, rfl⟩
    · exact ⟨n + 1, by rw [Function.iterate_succ_apply', hn, ((hChildren _ _).1 hc).2]⟩

variable [DecidableEq N] {T : SimpleGraph N} {postorder : List N}

/-- A parent chain to a node strictly below `s` in postorder never uses an edge at `s`. -/
private theorem reachable_delete_of_desc
    (hRoot : parent r = r) (hParent : ∀ x, x ≠ r → T.Adj x (parent x))
    (hChildren : ∀ s t, t ∈ children s ↔ t ≠ r ∧ parent t = s)
    (hPostorder : ∀ s t, t ∈ children s → postorder.idxOf t < postorder.idxOf s)
    {u b s : N} (c : N) (hu : Desc parent b u) (hb : postorder.idxOf b < postorder.idxOf s) :
    (T.deleteEdges {s(c, s)}).Reachable u b := by
  have hle (x : N) : postorder.idxOf x ≤ postorder.idxOf (parent x) := by
    by_cases hx : x = r
    · simp [hx, hRoot]
    · exact (hPostorder _ _ ((hChildren _ _).2 ⟨hx, rfl⟩)).le
  obtain ⟨n, rfl⟩ := hu
  induction n with
  | zero => exact .refl _
  | succ n ih =>
    rw [Function.iterate_succ_apply'] at hb ⊢
    let x := parent^[n] u
    have hx : postorder.idxOf x < postorder.idxOf s := (hle x).trans_lt hb
    have hpath := ih hx
    by_cases hr : x = r
    · have heq : parent x = x := by rw [hr, hRoot]
      exact heq.symm ▸ hpath
    · apply hpath.trans
      apply Adj.reachable
      refine deleteEdges_adj.mpr ⟨hParent x hr, ?_⟩
      have h₁ : x ≠ s := fun h => (ne_of_lt hx) (congrArg postorder.idxOf h)
      have h₂ : parent x ≠ s := fun h => (ne_of_lt hb) (congrArg postorder.idxOf h)
      change s(x, parent x) ∉ ({s(c, s)} : Set (Sym2 N))
      simp [h₁, h₂]

variable [DecidableEq A] {sch : N → Finset A}

omit [DecidableEq N] in
/-- Running intersection puts each shared attribute at both ends of a separating bridge. -/
private theorem mem_both_of_cut (hTree : T.IsTree)
    (hRunning : ∀ i j (p : T.Walk i j), p.IsPath → ∀ k ∈ p.support, sch i ∩ sch j ⊆ sch k)
    {c s u v : N} (he : T.Adj c s)
    (hu : (T.deleteEdges {s(c, s)}).Reachable u c)
    (hv : (T.deleteEdges {s(c, s)}).Reachable v s)
    {a : A} (hau : a ∈ sch u) (hav : a ∈ sch v) : a ∈ sch c ∧ a ∈ sch s := by
  obtain ⟨p, hp⟩ := hTree.connected.exists_isPath u v
  have hbridge := isAcyclic_iff_forall_adj_isBridge.mp hTree.isAcyclic he
  have hmem := p.mem_edges_of_not_reachable_deleteEdges
    (fun h => isBridge_iff.mp hbridge (hu.symm.trans (h.trans hv)))
  have h := hRunning _ _ p hp
  exact ⟨h _ (p.fst_mem_support_of_mem_edges hmem) (Finset.mem_inter.mpr ⟨hau, hav⟩),
    h _ (p.snd_mem_support_of_mem_edges hmem) (Finset.mem_inter.mpr ⟨hau, hav⟩)⟩

variable (hTree : T.IsTree)
  (hRunning : ∀ i j (p : T.Walk i j), p.IsPath → ∀ k ∈ p.support, sch i ∩ sch j ⊆ sch k)
  (hRoot : parent r = r) (hParent : ∀ x, x ≠ r → T.Adj x (parent x))
  (hChildren : ∀ s t, t ∈ children s ↔ t ≠ r ∧ parent t = s)
  (hPostorder : ∀ s t, t ∈ children s → postorder.idxOf t < postorder.idxOf s)

include hTree hRunning hRoot hParent hChildren hPostorder

/-- **A child carries every attribute shared across its parent edge.**
If the attribute occurs at the parent and in a descendant of the child, it occurs at the child.
The parent edges and postorder describe a join tree with the running-intersection property.

Source: Arenas et al., [Chapter 19, proof of Proposition 19.2, pp. 161–162](https://raw.githubusercontent.com/pdm-book/community/main/pdm-public.pdf#page=169),
for consistency of shared variables across the branches. -/
theorem mem_child_of_mem_parent_of_desc {s c u : N} (hc : c ∈ children s)
    (hu : Desc parent c u) {a : A} (has : a ∈ sch s) (hau : a ∈ sch u) : a ∈ sch c := by
  obtain ⟨hcr, hcs⟩ := (hChildren _ _).1 hc
  have he : T.Adj c s := hcs ▸ hParent c hcr
  have huc := reachable_delete_of_desc hRoot hParent hChildren hPostorder c hu (hPostorder _ _ hc)
  exact (mem_both_of_cut hTree hRunning he huc (.refl _) hau has).1

/-- **Distinct child subtrees share attributes only through their parent.**
An attribute occurring in two such subtrees must occur at the parent node.
The parent edges and postorder describe a join tree with the running-intersection property.

Source: Arenas et al., [Chapter 19, proof of Proposition 19.2, pp. 161–162](https://raw.githubusercontent.com/pdm-book/community/main/pdm-public.pdf#page=169),
for consistency of shared variables across the branches. -/
theorem mem_parent_of_desc_distinct_children {s c d u v : N} (hc : c ∈ children s)
    (hd : d ∈ children s) (hcd : c ≠ d) (hu : Desc parent c u) (hv : Desc parent d v)
    {a : A} (hau : a ∈ sch u) (hav : a ∈ sch v) : a ∈ sch s := by
  obtain ⟨hcr, hcs⟩ := (hChildren _ _).1 hc
  obtain ⟨hdr, hds⟩ := (hChildren _ _).1 hd
  have he : T.Adj c s := hcs ▸ hParent c hcr
  have hd' : T.Adj d s := hds ▸ hParent d hdr
  have huc := reachable_delete_of_desc hRoot hParent hChildren hPostorder c hu (hPostorder _ _ hc)
  have hvd := reachable_delete_of_desc hRoot hParent hChildren hPostorder c hv (hPostorder _ _ hd)
  have hds' : (T.deleteEdges {s(c, s)}).Adj d s :=
    deleteEdges_adj.mpr ⟨hd', by simp [hcd.symm, hd'.ne]⟩
  exact (mem_both_of_cut hTree hRunning he huc (hvd.trans hds'.reachable) hau hav).2

end Cslib.Databases.AcyclicSchema
