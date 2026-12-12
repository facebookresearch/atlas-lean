/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Mathlib.Data.Fintype.Card
public import Mathlib.Data.Finset.Insert
public import Mathlib.Data.List.Basic
import Mathlib.Tactic

/-! # Bounded parse witnesses below each generated word -/

@[expose] public section
namespace SubwordBasis
open Finset

/-- **A binary derivation records its yield, used nonterminals, height, and occurrence count.**
A terminal production contributes a single leaf. A binary production preserves the
order of the two child yields. Unit and empty productions are not part of this model.

Source: J. Erickson, Models of Computation, Spring 2018, updated 28 December 2018, Lecture 5,
§5.8, binary parse shape in Chomsky normal form, p. 15,
<https://jeffe.cs.illinois.edu/teaching/algorithms/models/all-models.pdf>. The lecture gives
binary and terminal rules in Chomsky normal form. The records are local. Defined here. -/
inductive Deriv {Q A : Type*} [DecidableEq Q] (atom : Q → A → Prop) (join : Q → Q → Q → Prop) :
    Q → List A → Finset Q → Nat → Nat → Prop where
  | leaf {q a} : atom q a → Deriv atom join q [a] {q} 1 1
  | branch {q l r u v L R h j k m} : join q l r → Deriv atom join l u L h k →
      Deriv atom join r v R j m → Deriv atom join q (u++v) (insert q (L ∪ R)) (max h j+1) (k+m+1)

private theorem below {Q A : Type*} [DecidableEq Q] {atom : Q → A → Prop} {join : Q → Q → Q → Prop}
    {q w S h k} (t : Deriv atom join q w S h k) {p} (m : p ∈ S) :
    ∃ v T j n,Deriv atom join p v T j n ∧ v.Sublist w ∧ n ≤ k := by
  induction t with
  | leaf a => simp only [mem_singleton] at m; subst p; exact ⟨_,_,_,_,.leaf a,.refl _,le_rfl⟩
  | branch rule left right il ir =>
    rcases mem_insert.mp m with rfl|inChild
    · exact ⟨_,_,_,_,.branch rule left right,.refl _,le_rfl⟩
    · rcases mem_union.mp inChild with ml|mr
      · obtain ⟨v,T,j,n,tree,s,le⟩ := il ml
        exact ⟨_,_,_,_,tree,s.trans (List.sublist_append_left ..),by omega⟩
      · obtain ⟨v,T,j,n,tree,s,le⟩ := ir mr
        exact ⟨_,_,_,_,tree,s.trans (List.sublist_append_right ..),by omega⟩

private theorem bounded {Q A : Type*} [DecidableEq Q]
    {atom : Q → A → Prop} {join : Q → Q → Q → Prop}
    {q w S h k} (t : Deriv atom join q w S h k)
    (least : ∀ v T j n, Deriv atom join q v T j n → v.Sublist w → k ≤ n) : h ≤ S.card := by
  induction t with
  | leaf => simp
  | @branch q l r u v L R h j k m rule left right il ir =>
    have hl := il (fun u' T h' k' d sub => by
      have z := least _ _ _ _ (.branch rule d right) (sub.append (.refl v)); omega)
    have hr := ir (fun v' T j' m' d sub => by
      have z := least _ _ _ _ (.branch rule left d) ((List.Sublist.refl u).append sub); omega)
    have fresh : q ∉ L ∪ R := by
      intro qm; rcases mem_union.mp qm with ml|mr
      · obtain ⟨u',T,h',k',d,sub,le⟩ := below left ml
        have no := least _ _ _ _ d (sub.trans (List.sublist_append_left u v)); omega
      · obtain ⟨v',T,j',m',d,sub,le⟩ := below right mr
        have no := least _ _ _ _ d (sub.trans (List.sublist_append_right u v)); omega
    rw [card_insert_of_notMem fresh]
    have lcap : L.card ≤ (L ∪ R).card := card_le_card subset_union_left
    have rcap : R.card ≤ (L ∪ R).card := card_le_card subset_union_right; omega

/-- **Truncation at the nonterminal count preserves all subsequence-minimal yields.**
Every generated word contains, as a subsequence, another word of the same nonterminal
with a parse within the height bound. The same truncation has exactly the same
upward closure and the same minimal words. This is relative to each given word,
not just one short witness for the grammar's nonemptiness.

Source: J. Erickson, Models of Computation, Spring 2018, updated 28 December 2018, Lecture 5,
§5.8, binary parse shape in Chomsky normal form, p. 15,
<https://jeffe.cs.illinois.edu/teaching/algorithms/models/all-models.pdf>. The text gives the
binary parse shape. The relative truncation and basis proof are local. Proved here. -/
theorem truncation {Q A : Type*} [Fintype Q] [DecidableEq Q] (atom : Q → A → Prop)
    (join : Q → Q → Q → Prop) (q : Q) :
    let lang := fun w => ∃ S h k,Deriv atom join q w S h k
    let small := fun w => ∃ S h k,Deriv atom join q w S h k ∧ h ≤ Fintype.card Q
    let minimal := fun (P : List A → Prop) w => P w ∧ ∀ v,P v → v.Sublist w → v=w
    (∀ w,lang w → ∃ v,small v ∧ v.Sublist w) ∧
      (∀ u,(∃ w,lang w ∧ w.Sublist u) ↔ ∃ v,small v ∧ v.Sublist u) ∧
      ∀ w,minimal lang w ↔ minimal small w := by
  classical
  intro lang small minimal
  have incl {w} (a : small w) : lang w := by obtain ⟨S,h,k,d,_⟩ := a; exact ⟨S,h,k,d⟩
  have reduce (w) (hw : lang w) : ∃ v,small v ∧ v.Sublist w := by
    let pred := fun k => ∃ v S h,Deriv atom join q v S h k ∧ v.Sublist w
    obtain ⟨S,h,k,d⟩ := hw; have ex : ∃ n,pred n := ⟨k,w,S,h,d,.refl _⟩
    obtain ⟨v,T,j,t,sub⟩ := Nat.find_spec ex
    have cap := bounded t (fun v' T' j' n d' sub' => Nat.find_min' ex ⟨v',T',j',d',sub'.trans sub⟩)
    exact ⟨v,⟨T,j,_,t,cap.trans (card_le_univ _)⟩,sub⟩
  refine ⟨reduce,?_,?_⟩
  · intro u; constructor
    · rintro ⟨w,hw,sub⟩; obtain ⟨v,m,s⟩ := reduce w hw; exact ⟨v,m,s.trans sub⟩
    · rintro ⟨v,m,s⟩; exact ⟨v,incl m,s⟩
  · intro w; constructor
    · rintro ⟨m,least⟩; obtain ⟨v,sm,s⟩ := reduce w m; have eq := least v (incl sm) s
      exact ⟨eq ▸ sm,fun v h => least v (incl h)⟩
    · rintro ⟨m,least⟩; refine ⟨incl m,?_⟩; intro v h s
      obtain ⟨u,sm,uv⟩ := reduce v h; have eq := least u sm (uv.trans s)
      exact s.antisymm (eq ▸ uv)

end SubwordBasis
