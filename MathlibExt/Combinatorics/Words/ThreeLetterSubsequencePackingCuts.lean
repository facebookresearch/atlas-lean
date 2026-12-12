/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Mathlib.Data.List.Count
public import Mathlib.Order.Bounds.Basic
import Mathlib.Tactic

/-! # Disjoint scattered triples and two cut certificates -/

@[expose] public section
namespace TriplePack

/-- **A packing uses each position for at most one copy of the pattern zero, one, two.**
The three totals count started copies, copies given a middle, and finished copies.
A middle or end can be used only if there is an unfinished copy waiting at that stage.
Thus the $i$th selected end, middle and start belong to one ordered copy. Other letters
and unused eligible positions can always be skipped.

Source: J. Erickson, Models of Computation, Spring 2018, updated 28 December 2018, Lecture 1,
§1.5, subsequences, p. 7,
<https://jeffe.cs.illinois.edu/teaching/algorithms/models/all-models.pdf>. The lecture
supplies scattered subsequences. Defined here. -/
inductive Plan : List Nat → Nat → Nat → Nat → Prop where
  | nil : Plan [] 0 0 0
  | skip {w a b c} (x) : Plan w a b c → Plan (w++[x]) a b c
  | start {w a b c} : Plan w a b c → Plan (w++[0]) (a+1) b c
  | mid {w a b c} : b<a → Plan w a b c → Plan (w++[1]) a (b+1) c
  | done {w a b c} : c<b → Plan w a b c → Plan (w++[2]) a b (c+1)

/-- **One greedy update uses each stage letter as soon as an eligible copy is waiting.**
The minimum with the preceding counter enforces the available supply of partial copies.

Source: J. Erickson, Models of Computation, Spring 2018, updated 28 December 2018, Lecture 1,
§1.5, subsequences, p. 7,
<https://jeffe.cs.illinois.edu/teaching/algorithms/models/all-models.pdf>. The text gives the
order of subsequence indices. Defined here. -/
def step (v : Nat × Nat × Nat) (x : Nat) :=
  let a := v.1+(if x=0 then 1 else 0)
  let b := min a (v.2.1+(if x=1 then 1 else 0))
  (a,b,min b (v.2.2+(if x=2 then 1 else 0)))

/-- **The maximum disjoint triple count equals the minimum three-region letter count.**
Choose two cuts in the word, possibly equal or at its ends. Sum the zeros before the
first cut, the ones between the cuts and the twos after the second cut. Every such
sum bounds the number of completed disjoint copies; some cut pair attains the greedy
packing count. Positions are not intervals: different copies can interleave.

Source: J. Erickson, Models of Computation, Spring 2018, updated 28 December 2018, Lecture 1,
§1.5, subsequences, p. 7,
<https://jeffe.cs.illinois.edu/teaching/algorithms/models/all-models.pdf>. The source
describes subsequences. The packing and cut duality are local. Proved here. -/
theorem cuts (w : List Nat) :
    let run := fun t : List Nat => t.foldl step (0,0,0)
    let k := (run w).2.2
    IsGreatest {n | ∃ a b,Plan w a b n} k ∧ IsLeast
      {n | ∃ u v t,w=u++v++t ∧ n=u.count 0+v.count 1+t.count 2} k := by
  intro run k
  have snoc (w x) : run (w++[x])=step (run w) x := by simp [run]
  have invariant (w) : (run w).2.2≤(run w).2.1 ∧ (run w).2.1≤(run w).1 := by
    cases w using List.reverseRecOn with | nil => decide | append_singleton w x =>
      rw [snoc]; exact ⟨min_le_left ..,min_le_left ..⟩
  have attain (w) : Plan w (run w).1 (run w).2.1 (run w).2.2 := by
    induction w using List.reverseRecOn with
    | nil => exact .nil
    | append_singleton w x ih =>
      have h := invariant w; rw [snoc]; rcases eq_or_ne x 0 with rfl|n0
      · simpa [step,min_eq_right,show (run w).2.1≤(run w).1+1 by omega,h.1] using Plan.start ih
      · rcases eq_or_ne x 1 with rfl|n1
        · by_cases space : (run w).2.1<(run w).1
          · simpa [step,min_eq_right,show (run w).2.1+1≤(run w).1 by omega,
              show (run w).2.2≤(run w).2.1+1 by omega] using Plan.mid space ih
          · have eq : (run w).2.1=(run w).1 := by omega
            simpa [step,eq,min_eq_right,h.1.trans h.2] using Plan.skip 1 ih
        · rcases eq_or_ne x 2 with rfl|n2
          · by_cases space : (run w).2.2<(run w).2.1
            · simpa [step,min_eq_right,h.2,show (run w).2.2+1≤(run w).2.1 by omega] using
                Plan.done space ih
            · have eq : (run w).2.2=(run w).2.1 := by omega
              simpa [step,eq,min_eq_right,h.2] using Plan.skip 2 ih
          · simpa [step,n0,n1,n2,min_eq_right,h.1,h.2] using Plan.skip x ih
  have domination {t a b c} (h : Plan t a b c) :
      c≤b ∧ b≤a ∧ a≤(run t).1 ∧ b≤(run t).2.1 ∧ c≤(run t).2.2 := by
    induction h with
    | nil => decide
    | skip x p ih => rw [snoc]; dsimp [step]; split_ifs <;> omega
    | start p ih => rw [snoc]; simp [step]; omega
    | mid lt p ih => rw [snoc]; simp [step]; omega
    | done lt p ih => rw [snoc]; simp [step]; omega
  let single (j : Nat) (x : Nat) := if x=j then 1 else 0
  have last (t : List Nat) (x j) : (t++[x]).count j=t.count j+single j x := by
    simp [single,List.count_cons]
  have layer (F G : List Nat → Nat) (j) (base : G []=F [])
      (next : ∀ t x,G (t++[x])=min (F (t++[x])) (G t+single j x)) (t) :
      IsLeast {n | ∃ u v,t=u++v ∧ n=F u+v.count j} (G t) := by
    induction t using List.reverseRecOn with
    | nil => refine ⟨⟨[],[],rfl,by simp [base]⟩,?_⟩; rintro _ ⟨u,v,e,rfl⟩; simp at e; grind
    | append_singleton t x ih =>
      rw [next]; obtain ⟨⟨u,v,e,b⟩,lb⟩ := ih; constructor
      · rcases le_total (F (t++[x])) (G t+single j x) with h|h
        · rw [min_eq_left h]; exact ⟨t++[x],[],by simp,by simp⟩
        · rw [min_eq_right h]; exact ⟨u,v++[x],by simp [e],by rw [last,b]; omega⟩
      · rintro n ⟨u,v,split,rfl⟩; cases v using List.reverseRecOn with
        | nil => rw [List.append_nil] at split; subst u; simp
        | append_singleton v y =>
          rw [←List.append_assoc] at split
          have xy : x=y := by have := congrArg List.getLast? split; simpa using this
          subst y; have e := List.append_cancel_right split
          have h := lb ⟨u,v,e,rfl⟩; rw [last]; omega
  have a (t : List Nat) : (run t).1=t.count 0 := by
    induction t using List.reverseRecOn with
    | nil => rfl
    | append_singleton t x ih => rw [snoc,last]; simp [step,single,ih]
  have two := layer (fun t => (run t).1) (fun t => (run t).2.1) 1 rfl (by intro t x; rw [snoc]; rfl)
  have three := layer (fun t => (run t).2.1) (fun t => (run t).2.2) 2 rfl
    (by intro t x; rw [snoc]; rfl) w
  refine ⟨⟨⟨_,_,attain w⟩,fun _ ⟨a,b,p⟩ => (domination p).2.2.2.2⟩,?intersection⟩
  case intersection =>
    obtain ⟨⟨p,t,e,sc⟩,lb⟩ := three; obtain ⟨⟨u,v,f,sv⟩,_⟩ := two p
    refine ⟨⟨u,v,t,by rw [←f,←e],by dsimp only [k]; rw [sc,sv,a]⟩,?_⟩
    rintro n ⟨u,v,t,whole,rfl⟩; have l := lb ⟨u++v,t,whole,rfl⟩
    have r := (two (u++v)).2 ⟨u,v,rfl,rfl⟩; rw [a] at r; dsimp only [k]; omega

/-- **The least number of deleted positions that destroys every triple is the packing count.**
One may delete arbitrary positions, retaining any subsequence. To eliminate all
scattered copies of zero, one, two, a shortest deletion can remove all occurrences
of the respective letters in the three regions of a minimizing cut. The empty word
and already avoiding inputs require no deletions.

Source: J. Erickson, Models of Computation, Spring 2018, updated 28 December 2018, Lecture 1,
§1.5, subsequences, p. 7,
<https://jeffe.cs.illinois.edu/teaching/algorithms/models/all-models.pdf>. The source gives
the subsequence relation. The deletion assertion is local. Proved here. -/
theorem deletion (w : List Nat) : IsLeast
    {n | ∃ t,t.Sublist w ∧ ¬[0,1,2].Sublist t ∧ n=w.length-t.length}
    (w.foldl step (0,0,0)).2.2 := by
  have skip (a : Nat) (p u v : List Nat) (no : a ∉ u) :
      (a::p).Sublist (u++v) ↔ (a::p).Sublist v := by
    induction u with
    | nil => rfl
    | cons b u ih => have ne : a≠b := by simpa using (fun e => no (List.mem_cons.mpr (Or.inl e)))
                     rw [List.cons_append,List.sublist_cons_iff]; simp [ne,ih (by simp_all)]
  have first (a : Nat) (s : List Nat) (m : a ∈ s) : ∃ u v,s=u++a::v ∧ a ∉ u := by
    induction s with
    | nil => simp at m
    | cons b s ih => by_cases eq : b=a
                     · subst b; exact ⟨[],s,rfl,by simp⟩
                     · obtain ⟨u,v,rfl,no⟩ := ih ((List.mem_cons.mp m).resolve_left (Ne.symm eq))
                       exact ⟨b::u,v,rfl,by simp [Ne.symm eq,no]⟩
  have blocks (s : List Nat) : ¬[0,1,2].Sublist s ↔
      ∃ u v t,s=u++v++t ∧ 0 ∉ u ∧ 1 ∉ v ∧ 2 ∉ t := by
    constructor
    · intro no; by_cases z : 0 ∈ s
      · obtain ⟨u,x,rfl,uz⟩ := first 0 s z
        have bad : ¬[1,2].Sublist x := fun h =>
          no ((h.cons_cons 0).trans (List.sublist_append_right ..))
        by_cases o : 1 ∈ x
        · obtain ⟨v,t,rfl,vo⟩ := first 1 x o
          have nt : 2 ∉ t := fun h =>
            bad (((List.singleton_sublist.mpr h).cons_cons 1).trans (List.sublist_append_right ..))
          exact ⟨u,0::v,1::t,by simp [List.append_assoc],uz,by simp [vo],by simp [nt]⟩
        · exact ⟨u,0::x,[],by simp,uz,by simp [o],by simp⟩
      · exact ⟨s,[],[],by simp,z,by simp,by simp⟩
    · rintro ⟨u,v,t,rfl,zu,ov,tt⟩ h; rw [List.append_assoc,skip 0 [1,2] u _ zu] at h
      have rev := h.reverse; simp only [List.reverse_append] at rev
      change [2,1,0].Sublist (t.reverse++v.reverse) at rev
      have r := (skip 2 [1,0] _ _ (by simpa using tt)).1 rev
      exact ov (by simpa using r.subset (by decide : 1 ∈ [2,1,0]))
  let keep (j : Nat) (s : List Nat) := s.filter (· != j)
  have bill (j) (s : List Nat) : (keep j s).length+s.count j=s.length := by
    induction s with
    | nil => rfl
    | cons a s ih => by_cases e : a=j <;> simp_all [keep] <;> omega
  have lb {a b : List Nat} (j) (sub : a.Sublist b) (no : j ∉ a) : a.length+b.count j≤b.length := by
    have m := (sub.filter (· != j)).length_le
    have e : keep j a=a := List.filter_eq_self.mpr (by intro x xm; simp; grind)
    change (keep j a).length≤(keep j b).length at m; rw [e] at m; have := bill j b; omega
  obtain ⟨⟨u,v,t,eq,best⟩,bound⟩ := (cuts w).2
  refine ⟨⟨keep 0 u++keep 1 v++keep 2 t,?_,?_,?_⟩,?_⟩
  · rw [eq]; exact (List.filter_sublist.append List.filter_sublist).append List.filter_sublist
  · exact (blocks _).2 ⟨_,_,_,rfl,by simp [keep],by simp [keep],by simp [keep]⟩
  · rw [best]; have l := congrArg List.length eq; simp at l ⊢
    have := bill 0 u; have := bill 1 v; have := bill 2 t; omega
  · rintro _ ⟨z,sub,no,rfl⟩; obtain ⟨a,b,c,rfl,az,bo,ct⟩ := (blocks _).1 no
    obtain ⟨x,y,ex,ab,cy⟩ := List.append_sublist_iff.mp sub
    obtain ⟨p,q,ep,ap,bq⟩ := List.append_sublist_iff.mp ab
    have lim := bound ⟨p,q,y,by rw [←ep,←ex],rfl⟩
    rw [best,ex,ep]; simp only [List.length_append]
    have := lb 0 ap az; have := lb 1 bq bo; have := lb 2 cy ct; omega

end TriplePack
