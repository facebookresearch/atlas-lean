/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import CSLibExt.Algorithms.Lean.Graph.JoinSets

set_option autoImplicit false

namespace Cslib.Algorithms.Lean.JoinSetsTests

-- The edge table is 0 → 1, 0 → 2, 1 → 3, 2 → 3.
private def diamond : Digraph (Fin 4) := Digraph.mk' fun a b =>
  (a == 0 && (b == 1 || b == 2)) || ((a == 1 || a == 2) && b == 3)

private instance : DecidableRel diamond.Adj :=
  inferInstanceAs (DecidableRel (Digraph.mk' _).Adj)

-- Independently enumerate all pairs of distinct incoming edges.
private theorem diamond_incoming_pair : ∀ a b z : Fin 4,
    diamond.Adj a z → diamond.Adj b z → a ≠ b → z = 3 := by decide

private theorem diamond_sink : ∀ b : Fin 4, ¬diamond.Adj 3 b := by decide

private theorem diamond_join_subset (S : Set (Fin 4)) : (joinSets diamond S).1 ⊆ {3} := by
  intro z hz
  obtain ⟨_, _, _, _, a, b, _, _, hp, hq, ha, hb, hd⟩ := mem_joinSets_fst_iff.mp hz
  have hab : a ≠ b := by
    rintro rfl
    exact hd (hp.getLast_eq ▸ List.getLast_mem hp.ne_nil)
      (hq.getLast_eq ▸ List.getLast_mem hq.ne_nil)
  exact Set.mem_singleton_iff.mpr (diamond_incoming_pair a b z ha hb hab)

private theorem diamond_join_exit {S : Set (Fin 4)} (h₁ : 1 ∈ S) (h₂ : 2 ∈ S) :
    3 ∈ (joinSets diamond S).1 := by
  exact mem_joinSets_fst_iff.mpr
    ⟨1, h₁, 2, h₂, 1, 2, [1], [2], List.isChainFromTo_singleton,
      List.isChainFromTo_singleton, by decide, by decide, by simp⟩

example : (joinSets diamond ({1, 2} : Set (Fin 4))).1 = {3} :=
  le_antisymm (diamond_join_subset _) (Set.singleton_subset_iff.mpr
    (diamond_join_exit (by simp) (by simp)))

-- Adding the sink to the starts cannot create any other join. Since {3} is closed
-- and both one-edge walks still exist among the allowed starts, J⁺ is exactly {3}.
example : (joinSets diamond ({1, 2} : Set (Fin 4))).2 = {3} := by
  have h := joinSets_snd_isLeast diamond ({1, 2} : Set (Fin 4))
  apply le_antisymm (h.2 (show (joinSets diamond ({1, 2} ∪ {3} : Set (Fin 4))).1 ⊆ {3} from
    diamond_join_subset _))
  exact Set.singleton_subset_iff.mpr (h.1 (diamond_join_exit
    (Set.mem_union_left _ (by simp)) (Set.mem_union_left _ (by simp))))

-- Empty starts give neither a join nor an iterated join.
example : (joinSets diamond (∅ : Set (Fin 4))) = (∅, ∅) := by
  have h : (joinSets diamond (∅ : Set (Fin 4))).1 ⊆ ∅ := by
    intro z hz
    obtain ⟨_, hx, _⟩ := mem_joinSets_fst_iff.mp hz
    exact hx
  have hclosed : (joinSets diamond ((∅ : Set (Fin 4)) ∪ ∅)).1 ⊆ ∅ := by
    simpa only [Set.union_empty] using h
  have hs := (joinSets_snd_isLeast diamond ∅).2 hclosed
  exact Prod.ext (Set.eq_empty_iff_forall_notMem.mpr (fun _ hz => h hz))
    (Set.eq_empty_iff_forall_notMem.mpr (fun _ hz => hs hz))

-- The two walks cannot both start at 0, even though 0 branches.
example : 3 ∉ (joinSets diamond ({0} : Set (Fin 4))).1 := by
  intro hz
  obtain ⟨x, hx, y, hy, _, _, _, _, hp, hq, _, _, hd⟩ := mem_joinSets_fst_iff.mp hz
  have hx' : x = 0 := Set.mem_singleton_iff.mp hx
  have hy' : y = 0 := Set.mem_singleton_iff.mp hy
  subst x y
  exact hd (hp.head_eq ▸ List.head_mem hp.ne_nil) (hq.head_eq ▸ List.head_mem hq.ne_nil)

-- The positive walk 1 → 3 cannot be paired with the null walk at 3.
example : 3 ∉ (joinSets diamond ({1, 3} : Set (Fin 4))).1 := by
  intro hz
  obtain ⟨x, hx, y, hy, a, b, _, _, hp, hq, ha, hb, hd⟩ := mem_joinSets_fst_iff.mp hz
  have start_eq (v w : Fin 4) (hv : v ∈ ({1, 3} : Set (Fin 4)))
      (hw : Relation.ReflTransGen diamond.Adj v w) (he : diamond.Adj w 3) : v = 1 := by
    rcases (show v = 1 ∨ v = 3 by simpa only [Set.mem_insert_iff, Set.mem_singleton_iff] using hv)
      with h₁ | rfl
    · exact h₁
    rcases hw.cases_head with rfl | ⟨t, ht, _⟩
    · exact (diamond_sink 3 he).elim
    · exact (diamond_sink t ht).elim
  have hx' := start_eq x a hx hp.reflTransGen ha
  have hy' := start_eq y b hy hq.reflTransGen hb
  subst x y
  exact hd (hp.head_eq ▸ List.head_mem hp.ne_nil) (hq.head_eq ▸ List.head_mem hq.ne_nil)

-- The two outgoing branches from 2 give distinct predecessors of 5. Nevertheless,
-- any positive walk from either source (0 or 1) to 5 passes through 2 before 5.
private def funnel : Digraph (Fin 6) := Digraph.mk' fun a b =>
  ((a == 0 || a == 1) && b == 2) || (a == 2 && (b == 3 || b == 4)) ||
    ((a == 3 || a == 4) && b == 5)

private instance : DecidableRel funnel.Adj :=
  inferInstanceAs (DecidableRel (Digraph.mk' _).Adj)

private theorem funnel_gate {s a : Fin 6} {p : List (Fin 6)} (hs : s = 0 ∨ s = 1)
    (ha : funnel.Adj a 5) (hp : p.IsChainFromTo funnel.Adj s a) : 2 ∈ p := by
  have firstEdge : ∀ u v : Fin 6, (u = 0 ∨ u = 1) → funnel.Adj u v → v = 2 := by decide
  have noDirect : ∀ u : Fin 6, (u = 0 ∨ u = 1) → ¬funnel.Adj u 5 := by decide
  rcases p with _ | ⟨u, _ | ⟨v, tail⟩⟩
  · exact (hp.ne_nil rfl).elim
  · have hu : u = s := hp.head_eq
    have huw : u = a := hp.getLast_eq
    exact (noDirect u (hu.symm ▸ hs) (huw.symm ▸ ha)).elim
  · have hu : u = s := hp.head_eq
    have hv := firstEdge u v (hu.symm ▸ hs) hp.isChain.rel
    exact List.mem_cons_of_mem _ (List.mem_cons.mpr (Or.inl hv.symm))

example : 5 ∉ (joinSets funnel ({0, 1} : Set (Fin 6))).1 := by
  intro hz
  obtain ⟨x, hx, y, hy, _, _, _, _, hp, hq, ha, hb, hd⟩ := mem_joinSets_fst_iff.mp hz
  simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hx hy
  exact hd (funnel_gate hx ha hp) (funnel_gate hy hb hq)

-- The full walks 0 → 1 → 0 and 2 → 0 converge at 0. The first walk must
-- visit 0 before its endpoint: its start is 0 and it has positive length.
private def cycle : Digraph (Fin 3) := Digraph.mk' fun a b =>
  (a == 0 && b == 1) || ((a == 1 || a == 2) && b == 0)

private instance : DecidableRel cycle.Adj :=
  inferInstanceAs (DecidableRel (Digraph.mk' _).Adj)

example : 0 ∈ (joinSets cycle ({0, 2} : Set (Fin 3))).1 := by
  refine mem_joinSets_fst_iff.mpr
    ⟨0, by simp, 2, by simp, 1, 2, [0, 1], [2], ?_, List.isChainFromTo_singleton,
      by decide, by decide, by simp⟩
  exact List.isChainFromTo_singleton.cons (by decide)

end Cslib.Algorithms.Lean.JoinSetsTests
