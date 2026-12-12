/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Mathlib.Data.List.Permutation
public import Mathlib.Data.Finset.Card
public import Mathlib.Data.Finset.Union
public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Tactic

/-! # Recovering pivot histories from complete pair observations -/

@[expose] public section
namespace PivotGraph
open Finset

/-- **A pivot compares to exactly the remaining keys not separated from it by an earlier pivot.**
Pairs are recorded in increasing rank order. The earlier pivots are the boundaries
of the currently live sorted segments.

Source: S. Arora and B. Barak, Computational Complexity: A Modern Approach, 8 January 2007
draft, §7.1, probabilistic transition choices, p. 116,
<https://theory.cs.princeton.edu/complexity/book.pdf>. The source gives random finite choices.
The partition comparison rule is local. Defined here. -/
def links (a : Nat) (remaining past : Finset Nat) :=
  (remaining.filter (fun b => ∀ z ∈ past,¬(min a b < z ∧ z < max a b))).image
    (fun b => (min a b,max a b))

/-- **Scanning a priority history accumulates all compared pairs over all live segments.**
Unlike selecting one fixed rank, comparisons on both sides of a pivot are observed.

Source: S. Arora and B. Barak, Computational Complexity: A Modern Approach, 8 January 2007
draft, §7.1, probabilistic transition choices, p. 116,
<https://theory.cs.princeton.edu/complexity/book.pdf>. The text supplies probabilistic
choices. The sorting observations are local. Defined here. -/
def scan (S H : Finset Nat) : List Nat → Finset (Nat × Nat)
  | [] => ∅ | a::w => links a (S.erase a) H ∪ scan (S.erase a) (insert a H) w

/-- **The inverse count splits by the earliest still-unread priority.**
A candidate pivot must explain exactly its own incident edges in the remaining
observation. Pairs not incident with it remain for later steps. The fuel is the
number of unread keys; invalid histories contribute zero.

Source: S. Arora and B. Barak, Computational Complexity: A Modern Approach, 8 January 2007
draft, §7.1, probabilistic transition choices, p. 116,
<https://theory.cs.princeton.edu/complexity/book.pdf>. The book gives finite random choices.
The inverse recurrence is local. Defined here. -/
def ways (k : Nat) (S H : Finset Nat) (E : Finset (Nat × Nat)) : Nat :=
  match k with
  | 0 => if S=∅ ∧ E=∅ then 1 else 0
  | n+1 => ∑ a ∈ S,if E.filter (fun p => p.1=a ∨ p.2=a)=links a (S.erase a) H then
      ways n (S.erase a) (insert a H) (E.filter (fun p => p.1≠a ∧ p.2≠a)) else 0

/-- **The priority words are permutations of the indicated remaining keys at the given length.**

Source: S. Arora and B. Barak, Computational Complexity: A Modern Approach, 8 January 2007
draft, §7.1, probabilistic transition choices, p. 116,
<https://theory.cs.princeton.edu/complexity/book.pdf>. The text describes finite random
choices. Defined here. -/
def orders : Nat → Finset Nat → Finset (List Nat)
  | 0,S => if S=∅ then {[]} else ∅
  | k+1,S => S.biUnion (fun a => (orders k (S.erase a)).image (a::·))

private theorem good (k S w) : w ∈ orders k S ↔ w.Nodup ∧ w.toFinset=S ∧ w.length=k := by
  induction k generalizing S w with
  | zero => cases w <;> by_cases h : S=∅ <;> simp [orders,h,eq_comm]
  | succ k ih => cases w with
    | nil => simp [orders]
    | cons a w => simp only [orders,mem_biUnion,mem_image,List.cons.injEq,List.nodup_cons,
                    List.toFinset_cons,List.length_cons,Nat.succ.injEq]
                  constructor
                  · rintro ⟨b,bm,v,vm,rfl,rfl⟩; obtain ⟨nd,e,l⟩ := (ih ..).1 vm
                    exact ⟨⟨by simp [←List.mem_toFinset,e],nd⟩,by simp [e,bm],l⟩
                  · rintro ⟨⟨am,nd⟩,eq,len⟩; subst S
                    refine ⟨a,by simp,w,(ih ..).2 ⟨nd,by simp [am],len⟩,rfl,rfl⟩

/-- **The recurrence counts the full priority orders giving a specified comparison graph.**
Distinct keys have a fixed rank order. One priority word selects the next pivot in
every segment. The whole observed pair set is matched exactly, not just checked for
missing edges. Each accepted pivot word occurs once. Dividing the count by the number
of priority permutations gives the observation probability for a uniform order.

Source: S. Arora and B. Barak, Computational Complexity: A Modern Approach, 8 January 2007
draft, §7.1, probabilistic transition choices, p. 116,
<https://theory.cs.princeton.edu/complexity/book.pdf>. The text supplies random choices. The
pivot model is specified here. Proved here. -/
theorem fiber (S : Finset Nat) (E : Finset (Nat × Nat)) :
    let F := (orders S.card S).filter (fun w => scan S ∅ w=E)
    (∀ w,w ∈ F ↔ w.Nodup ∧ w.toFinset=S ∧ scan S ∅ w=E) ∧ F.card=ways S.card S ∅ E := by
  classical
  intro F
  have range {s w H} (n : w.Nodup) (sz : w.toFinset=s) : ∀ e ∈ scan s H w,e.1 ∈ s ∧ e.2 ∈ s := by
    induction w generalizing s H with
    | nil => simp [scan]
    | cons a w ih => obtain ⟨am,nd⟩ := List.nodup_cons.mp n; intro e em
                     rw [scan] at em; rcases mem_union.mp em with m|m
                     · obtain ⟨b,bm,rfl⟩ := mem_image.mp m; have bh := (mem_filter.mp bm).1
                       rw [List.toFinset_cons] at sz; have ab : a ∈ s := sz ▸ mem_insert_self ..
                       have bs := (mem_erase.mp bh).2; rcases le_total a b with le|le <;> simp_all
                     · have eq : w.toFinset=s.erase a := by rw [←sz]; simp [am]
                       obtain ⟨x,y⟩ := ih nd eq _ m; exact ⟨(mem_erase.mp x).2,(mem_erase.mp y).2⟩
  have num (k S H E) : ((orders k S).filter (fun w => scan S H w=E)).card=ways k S H E := by
    induction k generalizing S H E with
    | zero => by_cases es : S=∅ <;> by_cases ee : E=∅ <;>
        simp [orders,ways,es,ee,Finset.filter_singleton,scan,Ne.symm]
    | succ k ih =>
      let tail (a) := E.filter (fun p => p.1≠a ∧ p.2≠a)
      let ok (a) := E.filter (fun p => p.1=a ∨ p.2=a)=links a (S.erase a) H
      let B (a) :=
        ((orders k (S.erase a)).filter (fun w => scan (S.erase a) (insert a H) w=tail a)).image
          (a::·)
      let part (a) := if ok a then B a else ∅
      have check (a w) (wm : w ∈ orders k (S.erase a)) : scan S H (a::w)=E ↔ ok a ∧
          scan (S.erase a) (insert a H) w=tail a := by
        let g := links a (S.erase a) H; let r := scan (S.erase a) (insert a H) w
        obtain ⟨nd,sz,_⟩ := (good ..).1 wm
        have incident (p) (pm : p ∈ g) : p.1=a ∨ p.2=a := by
          obtain ⟨b,_,rfl⟩ := mem_image.mp pm; rcases le_total a b with e|e <;> simp_all
        have miss (p) (pm : p ∈ r) : p.1≠a ∧ p.2≠a := by
          have x := range (H:=insert a H) nd sz p pm
          exact ⟨(mem_erase.mp x.1).1,(mem_erase.mp x.2).1⟩
        change g ∪ r=E ↔ _; dsimp only [ok,tail]; constructor
        · rintro eq; rw [←eq]; constructor <;> ext p <;> simp <;> grind
        · rintro ⟨gc,rc⟩; ext p; simp only [mem_union]
          have first' : p ∈ g ↔ p ∈ E ∧ (p.1=a ∨ p.2=a) := by
            change p ∈ links a _ _ ↔ _; rw [←gc]; exact mem_filter
          have rest : p ∈ r ↔ p ∈ E ∧ (p.1≠a ∧ p.2≠a) := by
            change p ∈ scan _ _ _ ↔ _; rw [rc]; exact mem_filter
          rw [first',rest]; tauto
      have eq : (orders (k+1) S).filter (fun w => scan S H w=E)=S.biUnion part := by
        ext v; simp only [orders,mem_filter,mem_biUnion,mem_image]; constructor
        · rintro ⟨⟨a,am,w,wm,rfl⟩,hit⟩; obtain ⟨yes,tail'⟩ := (check a w wm).1 hit
          refine ⟨a,am,?_⟩; dsimp [part]; rw [ite_eq_left yes]
          exact mem_image.mpr ⟨w,mem_filter.mpr ⟨wm,tail'⟩,rfl⟩
        · rintro ⟨a,am,m⟩; by_cases yes : ok a
          · change v ∈ (if ok a then B a else ∅) at m; rw [ite_eq_left yes] at m
            obtain ⟨w,wm,rfl⟩ := mem_image.mp m; obtain ⟨wo,we⟩ := mem_filter.mp wm
            exact ⟨⟨a,am,w,wo,rfl⟩,(check a w wo).2 ⟨yes,we⟩⟩
          · simp [part,yes] at m
      have dis : (S : Set Nat).PairwiseDisjoint part := by
        intro i im j jm ne; apply disjoint_left.mpr; intro w m h
        by_cases a : ok i <;> by_cases b : ok j <;> simp_all [part,B,mem_image]; grind
      rw [eq,card_biUnion dis,ways]; apply sum_congr rfl; intro a am; dsimp only [part]
      by_cases yes : ok a
      · rw [ite_eq_left yes,ite_eq_left yes]; dsimp only [B]
        rw [card_image_of_injective _ List.cons_injective,ih]
      · rw [ite_eq_right yes,ite_eq_right yes]; rfl
  refine ⟨?_,num ..⟩; intro w; simp only [F,mem_filter,good]; constructor
  · tauto
  · rintro ⟨nd,eq,e⟩; exact ⟨⟨nd,eq,by rw [←eq,List.toFinset_card_of_nodup nd]⟩,e⟩

/-- **The graph counts partition the factorial space of complete priority permutations.**
Summing only over actually observed graphs already gives the whole population. An
unobserved graph has zero count, so there is no conditioning on successful scans.

Source: S. Arora and B. Barak, Computational Complexity: A Modern Approach, 8 January 2007
draft, §7.1, probabilistic transition choices, p. 116,
<https://theory.cs.princeton.edu/complexity/book.pdf>. The book supplies uniform choices. The
graph normalization is local. Proved here. -/
theorem population (S : Finset Nat) :
    let P := orders S.card S; let graphs := P.image (scan S ∅)
    (∑ E ∈ graphs,ways S.card S ∅ E)=S.card.factorial ∧
      ∀ E,0 < ways S.card S ∅ E ↔ E ∈ graphs := by
  classical
  intro P graphs
  have domain : P=S.toList.permutations.toFinset := by
    ext w; rw [List.mem_toFinset,List.mem_permutations,good]; constructor
    · rintro ⟨n,e,_⟩; apply List.perm_of_nodup_nodup_toFinset_eq n S.nodup_toList
      simpa using e
    · intro h; have eq : w.toFinset=S := by ext i; simpa using (h.mem_iff (a:=i))
      exact ⟨h.nodup_iff.mpr S.nodup_toList,eq,by simpa using h.length_eq⟩
  have total : P.card=S.card.factorial := by
    rw [domain,List.toFinset_card_of_nodup (List.nodup_permutations _ S.nodup_toList),
      List.length_permutations,Finset.length_toList]
  have count (E) : (P.filter (fun w => scan S ∅ w=E)).card=ways S.card S ∅ E := (fiber S E).2
  constructor
  · rw [←total,card_eq_sum_card_fiberwise (s:=P) (t:=graphs) (f:=scan S ∅)
      (fun w m => mem_image_of_mem _ m)]; exact sum_congr rfl (fun E _ => (count E).symm)
  · intro E; rw [←count,card_pos]; constructor
    · rintro ⟨w,wm⟩; obtain ⟨pm,rfl⟩ := mem_filter.mp wm; exact mem_image_of_mem _ pm
    · rintro em; obtain ⟨w,wm,rfl⟩ := mem_image.mp em
      exact ⟨w,mem_filter.mpr ⟨wm,rfl⟩⟩

end PivotGraph
