/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Data.Finset.Powerset
public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Tactic

/-! # Pivotal upgrades between successive component-survival layers -/

@[expose] public section
namespace PivotalFlux
open Finset

/-- **Count upgrades that turn a failed component mask into a successful one.**
A mask contains precisely the live components. One previously absent component is added.
The sum distinguishes the pre-upgrade mask and the component switched on.

Source: S. Arora and B. Barak, Computational Complexity: A Modern Approach, 8 January 2007
draft, Example 9.1, p. 171, <https://theory.cs.princeton.edu/complexity/book.pdf>. That
passage motivates the count: it counts the subgraphs in which node 1 has a path to node n.
It does not define this statistic. This statistic refines survival counts
by the location of the success boundary. -/
def flux {V : Type*} [DecidableEq V] (U : Finset V) (ok : Finset V → Bool) (k : Nat) :=
  ∑ s ∈ U.powersetCard k, if ok s then 0 else ((U \ s).filter (fun i => ok (insert i s))).card

/-- **Adjacent layer counts determine the number of pivotal upgrades in a monotone system.**
Use any finite component set and any success predicate preserved by adding live components.
A successful upper-layer configuration has exactly $k+1$ downward edges. Those with a
successful lower endpoint contribute $N-k$ edges per successful lower configuration;
all remaining edges are pivotal. Thus equality of the two scaled success counts means
that no single component can cause a transition to success between these layers.

Source: S. Arora and B. Barak, Computational Complexity: A Modern Approach, 8 January 2007
draft, Example 9.1, p. 171, <https://theory.cs.princeton.edu/complexity/book.pdf>. That
passage motivates the identity: it counts the subgraphs in which node 1 has a path to node n.
It does not state this identity, which is proved here. -/
theorem balance {V : Type*} [DecidableEq V] (U : Finset V) (ok : Finset V → Bool)
    (mono : ∀ s t, s ⊆ t → ok s = true → ok t = true) (k : Nat) :
    let low := ((U.powersetCard k).filter (fun s => ok s)).card
    let high := ((U.powersetCard (k+1)).filter (fun s => ok s)).card
    flux U ok k+(U.card-k)*low=(k+1)*high ∧ (flux U ok k=0 ↔ (U.card-k)*low=(k+1)*high) := by
  classical
  intro low high
  let L := U.powersetCard k; let H := (U.powersetCard (k+1)).filter (fun s => ok s)
  let up (s : Finset V) := (U \ s).filter (fun i => ok (insert i s))
  have swap : (∑ s ∈ L, (up s).card)=∑ t ∈ H, t.card := by
    have f (s : Finset V) (hs : s ∈ L) : (up s).card=(H.filter (fun t => s ⊆ t)).card := by
      obtain ⟨sub,sz⟩ := Finset.mem_powersetCard.mp hs
      apply Finset.card_bij (fun i _ => insert i s)
      · intro i hi; obtain ⟨m,o⟩ := mem_filter.mp hi; obtain ⟨inU,out⟩ := mem_sdiff.mp m
        exact mem_filter.mpr ⟨mem_filter.mpr ⟨mem_powersetCard.mpr
          ⟨insert_subset inU sub,by simp [out,sz]⟩,o⟩,subset_insert ..⟩
      · intro i hi j hj e; have mi := (mem_sdiff.mp (mem_filter.mp hi).1).2
        have mj := (mem_sdiff.mp (mem_filter.mp hj).1).2; grind
      · intro t ht; obtain ⟨ht,st⟩ := mem_filter.mp ht; obtain ⟨hT,o⟩ := mem_filter.mp ht
        obtain ⟨subT,zt⟩ := mem_powersetCard.mp hT
        have d : (t \ s).card=1 := by rw [card_sdiff_of_subset st,zt,sz]; omega
        obtain ⟨i,eq⟩ := card_eq_one.mp d
        have iD : i ∈ t \ s := by simp [eq]
        have rel : insert i s=t := by rw [insert_eq,←eq,sdiff_union_of_subset st]
        refine ⟨i,mem_filter.mpr ⟨mem_sdiff.mpr ⟨subT (mem_sdiff.mp iD).1,(mem_sdiff.mp iD).2⟩,
          by simpa [rel] using o⟩,rel⟩
    have down (t : Finset V) (ht : t ∈ H) : (L.filter (fun s => s ⊆ t)).card=t.card := by
      obtain ⟨sub,sz⟩ := mem_powersetCard.mp (mem_filter.mp ht).1
      have eq : L.filter (fun s => s ⊆ t)=t.powersetCard k := by ext s; simp [L]; grind
      rw [eq,card_powersetCard,sz,Nat.choose_succ_self_right]
    rw [Finset.sum_congr rfl f]
    have ind (s : Finset V) : (H.filter (fun t => s ⊆ t)).card=∑ t ∈ H, if s ⊆ t then 1 else 0 := by
      simp
    simp_rw [ind]; rw [Finset.sum_comm]
    apply Finset.sum_congr rfl; intro t ht; simpa using down t ht
  have upper : (∑ t ∈ H,t.card)=(k+1)*high := by
    rw [Finset.sum_congr rfl (g:=fun _ => k+1) (fun t ht =>
      (mem_powersetCard.mp (mem_filter.mp ht).1).2)]
    simp [high,Nat.mul_comm]
  have localEq (s : Finset V) (hs : s ∈ L) (h : ok s=true) : (up s).card=U.card-k := by
    obtain ⟨sub,sz⟩ := mem_powersetCard.mp hs
    have eq : up s=U \ s := by ext i; simp [up]; grind [mono s (insert i s) (subset_insert ..) h]
    rw [eq,card_sdiff_of_subset sub,sz]
  have lower : flux U ok k+(U.card-k)*low=∑ s ∈ L,(up s).card := by
    unfold flux; change (∑ s ∈ L, if ok s then 0 else (up s).card)+_= _
    have ct : (U.card-k)*low=∑ s ∈ L, if ok s then U.card-k else 0 := by
      rw [←sum_filter]; simp [low,L,Nat.mul_comm]
    rw [ct,←Finset.sum_add_distrib]; apply Finset.sum_congr rfl; intro s hs
    cases e : ok s <;> simp [e,localEq,hs]
  have h := lower.trans (swap.trans upper); exact ⟨h,by omega⟩

end PivotalFlux
