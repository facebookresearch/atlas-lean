/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Algorithms.Lean.Graph.TreeVertexIntegrity.Packing

/-!
# Feasibility and minimality for a fixed component cap

Prove feasibility by keeping, for each survivor, a small neighbor-closed block. A block
no longer active cannot touch an exposed root. At a deleted vertex the previous blocks
are sealed; at a kept vertex the new active block is itself within the cap.
-/

public section

namespace Cslib.Algorithms.Lean.TreeVertexIntegrity

open Finset SimpleGraph SimpleGraph.VertexIntegrity

variable {α : Type*} [DecidableEq α]

private def Closed (F : Forest α) (D B : Finset α) :=
  ∀ x ∈ B, ∀ y ∉ D, F.graph.Adj x y → y ∈ B

private structure Bounds (F : Forest α) (k : ℕ) (z : Result α) : Prop where
  root_active : ∀ x ∈ F.roots, x ∉ z.cut → x ∈ z.active
  active_closed : Closed F z.cut z.active
  cover : ∀ x ∈ F.verts, x ∉ z.cut → ∃ B : Finset α, x ∈ B ∧ B ⊆ F.verts ∧
    B.card ≤ k ∧ Closed F z.cut B ∧ (x ∉ z.active → Disjoint B F.roots)

private lemma joined {A B : Forest α} {D E X : Finset α} (dis : Disjoint A.verts B.verts)
    (sub : X ⊆ A.verts) (cl : Closed A D X) : Closed (.join A B) (D ∪ E) X := by
  intro x hx y hy e; rcases e with a | b
  · exact cl x hx y (fun h => hy (mem_union_left _ h)) a
  · exact (disjoint_left.mp dis (sub hx) (B.endpoints b).1).elim

private lemma joinedRight {A B : Forest α} {D E X : Finset α} (dis : Disjoint A.verts B.verts)
    (sub : X ⊆ B.verts) (cl : Closed B E X) : Closed (.join A B) (D ∪ E) X := by
  intro x hx y hy e; apply joined (E := D) dis.symm sub cl x hx y (by rwa [union_comm])
  exact Or.symm e

private theorem bounds (F : Forest α) (v : F.Valid) (k : ℕ) : Bounds F k (sweep k F) := by
  induction F with
  | empty => constructor <;> simp [Forest.verts,Forest.roots,sweep,Closed]
  | join A B ia ib =>
    obtain ⟨va,vb,dis⟩ := v; have a := ia va; have b := ib vb
    have sa := (sweep_packing A va k).2.1; have sb := (sweep_packing B vb k).2.1
    constructor
    · intro x m n; rcases mem_union.mp m with m | m
      · exact mem_union_left _ (a.root_active x m (fun h => n (mem_union_left _ h)))
      · exact mem_union_right _ (b.root_active x m (fun h => n (mem_union_right _ h)))
    · intro x m y n e; rcases mem_union.mp m with m | m
      · exact mem_union_left _ (joined dis sa a.active_closed x m y n e)
      · exact mem_union_right _ (joinedRight dis sb b.active_closed x m y n e)
    · intro x mx alive; rcases mem_union.mp mx with h | h
      · obtain ⟨X,m,sub,cap,cl,sep⟩ := a.cover x h (fun hx => alive (mem_union_left _ hx))
        exact ⟨X,m,sub.trans subset_union_left,cap,joined dis sub cl,fun outside =>
          disjoint_union_right.mpr ⟨sep (fun hx => outside (mem_union_left _ hx)),
            dis.mono sub B.roots_sub⟩⟩
      · obtain ⟨X,m,sub,cap,cl,sep⟩ := b.cover x h (fun hx => alive (mem_union_right _ hx))
        exact ⟨X,m,sub.trans subset_union_right,cap,joinedRight dis sub cl,fun outside =>
          disjoint_union_right.mpr ⟨dis.symm.mono sub A.roots_sub,
            sep (fun hx => outside (mem_union_right _ hx))⟩⟩
  | plant q F ih =>
    obtain ⟨vf,fresh⟩ := v; have a := ih vf; let z := sweep k F; let S := insert q z.active
    let T := Forest.plant q F
    have sub : S ⊆ T.verts := insert_subset_insert _ (sweep_packing F vf k).2.1
    have lifted {X D : Finset α} (inside : X ⊆ F.verts) (cl : Closed F z.cut X) (del : z.cut ⊆ D)
        (barrier : q ∈ D ∨ Disjoint X F.roots) : Closed T D X := by
      intro x m y live e; rcases e with old | ⟨_,⟨rfl,_⟩ | ⟨rfl,r⟩⟩
      · exact cl x m y (fun h => live (del h)) old
      · exact (fresh (inside m)).elim
      · rcases barrier with killed | away
        · exact (live killed).elim
        · exact (disjoint_left.mp away m r).elim
    by_cases over : k < S.card
    · rw [sweep,ite_eq_left over]; constructor
      · simp [Forest.roots]
      · simp [Closed]
      · intro x mx alive
        have neq : x ≠ q := fun eq => alive (eq ▸ mem_insert_self ..)
        have inside := (mem_insert.mp mx).resolve_left neq
        obtain ⟨X,m,u,size,cl,_⟩ := a.cover x inside (fun h => alive (mem_insert_of_mem h))
        exact ⟨X,m,u.trans (subset_insert ..),size,
          lifted u cl (subset_insert ..) (.inl (mem_insert_self ..)),
          fun _ => disjoint_singleton_right.mpr (fun h => fresh (u h))⟩
    · have safe : Closed T z.cut S := by
        intro x m y live e; rcases e with edge | ⟨_,⟨rfl,r⟩ | ⟨rfl,_⟩⟩
        · rcases mem_insert.mp m with rfl | h
          · exact (fresh (F.endpoints edge).1).elim
          · exact mem_insert_of_mem (a.active_closed _ h _ live edge)
        · exact mem_insert_of_mem (a.root_active _ r live)
        · exact mem_insert_self ..
      rw [sweep,ite_eq_right over]; constructor
      · intro x h _; obtain rfl := mem_singleton.mp h; exact mem_insert_self ..
      · exact safe
      · intro x mx alive; by_cases stays : x ∈ S
        · exact ⟨S,stays,sub,not_lt.mp over,safe,fun h => (h stays).elim⟩
        · have nroot : x ≠ q := fun eq => stays (eq ▸ mem_insert_self ..)
          obtain ⟨X,m,u,size,cl,barrier⟩ := a.cover x ((mem_insert.mp mx).resolve_left nroot) alive
          have freeze := barrier (fun h => stays (mem_insert_of_mem h))
          exact ⟨X,m,u.trans (subset_insert ..),size,lifted u cl Subset.rfl (.inr freeze),
            fun _ => disjoint_singleton_right.mpr (fun h => fresh (u h))⟩

/-- **Optimal deletion count for a fixed component cap.** The actual induced residual
graph satisfies the cap, and every other deletion set satisfying it deletes at least as
many vertices. The lower bound does not assume that the competitor followed the sweep.

Source: the cap objective of Drange et al., [§1](https://arxiv.org/pdf/1403.6331v2#page=2).
The postorder construction and disjoint certificate of optimality are proved here. -/
theorem cap_spec (F : Forest α) (v : F.Valid) (k : ℕ) :
    let D := (sweep k F).cut
    D ⊆ F.verts ∧ largest F.graph (F.verts \ D) ≤ k ∧
      ∀ X : Finset α, largest F.graph (F.verts \ X) ≤ k → D.card ≤ X.card := by
  obtain ⟨sub,_,balance,sep,good⟩ := sweep_packing F v k
  refine ⟨sub,largest_le_of_closed _ _ _ ?_,?_⟩
  · intro x hx; obtain ⟨m,alive⟩ := mem_sdiff.mp hx
    obtain ⟨B,mem,_,cap,cl,_⟩ := (bounds F v k).cover x m alive
    exact ⟨B,mem,cap,fun a ha b hb e => cl a ha b (mem_sdiff.mp hb).2 e⟩
  · intro X ok; exact balance ▸ packing_le ok _ sep good

/-- **Maximum packing at a cap.** Among all lists of disjoint connected subsets of
more than `k` original vertices, the obstruction list constructed during the sweep has
greatest length. The input is a forest, not a precomputed family of allowable subtrees.

Source: built here as a dual certificate for the cap problem in Drange et al.,
[§1](https://arxiv.org/pdf/1403.6331v2#page=2). -/
theorem max_packing (F : Forest α) (v : F.Valid) (k) :
    IsGreatest {n | ∃ P : List (Finset α), P.Pairwise Disjoint ∧ P.length = n ∧
      ∀ B ∈ P, B ⊆ F.verts ∧ k < B.card ∧ ∃ r ∈ B, ∀ x ∈ B, Within F.graph B r x}
      (sweep k F).pack.length := by
  obtain ⟨_,_,balance,sep,good⟩ := sweep_packing F v k
  refine ⟨⟨_,sep,rfl,good⟩,?_⟩; rintro _ ⟨P,dis,rfl,conn⟩
  rw [balance]; exact packing_le (cap_spec F v k).2.1 P dis conn

end Cslib.Algorithms.Lean.TreeVertexIntegrity
