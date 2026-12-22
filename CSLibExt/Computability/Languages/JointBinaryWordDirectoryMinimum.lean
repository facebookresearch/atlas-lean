/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Mathlib.Data.List.Sublists
public import Mathlib.Data.Finset.Max
public import Mathlib.Data.Finset.Powerset
import Mathlib.Tactic

/-! # Choosing a joint binary concatenation directory -/

@[expose] public section
namespace WordDirectory
open Finset

/-- **A directory appends either a terminal entry or the concatenation of two earlier entries.**
The state is the set of distinct yields already available, but the clock charges for
every entry, including a redundant one. The same earlier word may supply both operands.

Source: J. Erickson, Models of Computation, Spring 2018, updated 28 December 2018, Lecture 5,
§5.8, binary and terminal rules, p. 15,
<https://jeffe.cs.illinois.edu/teaching/algorithms/models/all-models.pdf>. The source supplies
terminal and binary rules. The directory cost is local. Defined here. -/
inductive Build {A : Type*} [DecidableEq A] : Nat → Finset (List A) → Prop where
  | empty : Build 0 ∅
  | leaf {n S} (a : A) : Build n S → Build (n+1) (insert [a] S)
  | cat {n S} {u v : List A} : Build n S → u ∈ S → v ∈ S → Build (n+1) (insert (u++v) S)

/-- **A split-closed dictionary gives each nonterminal entry a decomposition inside the family.**
The empty word is not an entry. Both factors in a nonterminal rule are therefore
strictly shorter than the entry they produce.

Source: J. Erickson, Models of Computation, Spring 2018, updated 28 December 2018, Lecture 5,
§5.8, binary and terminal rules, p. 15,
<https://jeffe.cs.illinois.edu/teaching/algorithms/models/all-models.pdf>. The lecture
supplies binary productions. The choice of word factors is local. Defined here. -/
def Closed {A : Type*} (D : Finset (List A)) := ∀ w ∈ D,w≠[] ∧
  ((∃ a,w=[a]) ∨ ∃ u ∈ D,∃ v ∈ D,w=u++v)

/-- **The factor universe consists of the nonempty contiguous factors of the target words.**
Subsequences are used only to enumerate candidates; the final filter requires a
contiguous occurrence in at least one target.

Source: J. Erickson, Models of Computation, Spring 2018, updated 28 December 2018, Lecture 5,
§5.8, binary and terminal rules, p. 15,
<https://jeffe.cs.illinois.edu/teaching/algorithms/models/all-models.pdf>. The text gives word
yields. This finite search universe is local. Defined here. -/
def factors {A : Type*} [DecidableEq A] (T : Finset (List A)) :=
  T.biUnion (fun w => w.sublists.toFinset.filter (fun u => u≠[] ∧ u <:+: w))

open scoped Classical in
/-- **A smallest split-closed factor family attains the minimum joint directory size.**
Every candidate family can be built with exactly one operation per distinct word.
Conversely any directory containing the targets can drop entries not occurring in a
target, even if different targets use different splits or reuse a common factor.
The finite minimization works for an empty target family. A target equal to the empty
word is infeasible, rather than being generated at no charge.

Source: J. Erickson, Models of Computation, Spring 2018, updated 28 December 2018, Lecture 5,
§5.8, binary and terminal rules, p. 15,
<https://jeffe.cs.illinois.edu/teaching/algorithms/models/all-models.pdf>. The lecture gives
the two production forms. The joint optimum is local. Proved here. -/
theorem minimum {A : Type*} [DecidableEq A] (T : Finset (List A)) :
    let U := factors T; let candidates := U.powerset.filter (fun D => T ⊆ D ∧ Closed D)
    (∀ D : Finset (List A),Closed D ↔ Build D.card D) ∧
    (∀ k,(∃ n ≤ k,∃ S,Build n S ∧ T ⊆ S) ↔ ∃ D ∈ candidates,D.card ≤ k) ∧
    (candidates.Nonempty ↔ [] ∉ T) := by
  classical
  intro U candidates
  have inv {n} {S : Finset (List A)} (p : Build n S) : Closed S ∧ S.card ≤ n := by
    induction p with
    | empty => simp [Closed]
    | @leaf n S a _ ih =>
      refine ⟨?_,(card_insert_le ..).trans (Nat.succ_le_succ ih.2)⟩
      intro w wm; rcases mem_insert.mp wm with rfl|m
      · exact ⟨by simp,Or.inl ⟨a,rfl⟩⟩
      · obtain ⟨ne,h⟩ := ih.1 _ m; refine ⟨ne,h.imp id ?_⟩
        rintro ⟨u,um,v,vm,e⟩; exact ⟨u,mem_insert_of_mem um,v,mem_insert_of_mem vm,e⟩
    | @cat n S u v _ um vm ih =>
      refine ⟨?_,(card_insert_le ..).trans (Nat.succ_le_succ ih.2)⟩
      intro w wm; rcases mem_insert.mp wm with rfl|m
      · exact ⟨by simp [(ih.1 u um).1],Or.inr ⟨u,mem_insert_of_mem um,v,mem_insert_of_mem vm,rfl⟩⟩
      · obtain ⟨ne,h⟩ := ih.1 _ m; refine ⟨ne,h.imp id ?_⟩
        rintro ⟨a,am,b,bm,e⟩; exact ⟨a,mem_insert_of_mem am,b,mem_insert_of_mem bm,e⟩
  have construct (S : Finset (List A)) (cl : Closed S) : Build S.card S := by
    induction eqn : S.card using Nat.strong_induction_on generalizing S with | ind n rec =>
      by_cases h : S.Nonempty
      · obtain ⟨w,m,maximal⟩ := exists_max_image S List.length h
        have smaller {a b v} (vm : v ∈ S) (e : v=a++b) (am : a ∈ S) (bm : b ∈ S) :
            a ∈ S.erase w ∧ b ∈ S.erase w := by
          have va := maximal v vm; rw [e,List.length_append] at va
          have pa := List.length_pos_iff.mpr (cl a am).1;
          have pb := List.length_pos_iff.mpr (cl b bm).1
          exact ⟨mem_erase.mpr ⟨by rintro rfl; omega,am⟩,mem_erase.mpr ⟨by rintro rfl; omega,bm⟩⟩
        have sub : Closed (S.erase w) := by
          intro v mem; obtain ⟨ne,h⟩ := cl v (mem_erase.mp mem).2
          refine ⟨ne,h.imp id ?_⟩; rintro ⟨a,am,b,bm,e⟩
          obtain ⟨l,r⟩ := smaller (mem_erase.mp mem).2 e am bm; exact ⟨a,l,b,r,e⟩
        have lt : (S.erase w).card < n := eqn ▸ card_erase_lt_of_mem m
        have ih := rec _ lt (S.erase w) sub rfl
        have size : (S.erase w).card+1=n := by
          rw [←eqn,card_erase_of_mem m]; have := card_pos.mpr h; omega
        have add : Build ((S.erase w).card+1) (insert w (S.erase w)) := by
          rcases (cl w m).2 with ⟨a,e⟩|⟨a,am,b,bm,e⟩
          · subst w; exact Build.leaf a ih
          · obtain ⟨l,r⟩ := smaller m e am bm; subst w; exact Build.cat ih l r
        rwa [size,insert_erase m] at add
      · subst n; rw [not_nonempty_iff_eq_empty.mp h]; exact .empty
  have fact (w : List A) : w ∈ U ↔ w≠[] ∧ ∃ t ∈ T,w <:+: t := by
    simp only [U,factors,mem_biUnion,mem_filter,List.mem_toFinset,List.mem_sublists]; constructor
    · rintro ⟨t,tm,_,n,e⟩; exact ⟨n,t,tm,e⟩
    · rintro ⟨n,t,tm,e⟩; exact ⟨t,tm,e.sublist,n,e⟩
  have cap (w : List A) (wm : w ∈ U) {a b : List A} (e : w=a++b) (an : a≠[]) (bn : b≠[]) :
      a ∈ U ∧ b ∈ U := by
    obtain ⟨_,t,tm,i⟩ := (fact w).1 wm; subst w
    exact ⟨(fact a).2 ⟨an,t,tm,List.infix_append_left.trans i⟩,
      (fact b).2 ⟨bn,t,tm,List.infix_append_right.trans i⟩⟩
  have budget (k) : (∃ n ≤ k,∃ S,Build n S ∧ T ⊆ S) ↔ ∃ D ∈ candidates,D.card ≤ k := by
    constructor
    · rintro ⟨n,lim,S,run,ts⟩; obtain ⟨cl,lb⟩ := inv run
      refine ⟨S ∩ U,mem_filter.mpr ⟨mem_powerset.mpr inter_subset_right,?_,?_⟩,
        (card_le_card inter_subset_left).trans (lb.trans lim)⟩
      · intro t tm; exact mem_inter.mpr ⟨ts tm,(fact t).2 ⟨(cl t (ts tm)).1,t,tm,List.infix_refl _⟩⟩
      · intro w wm; obtain ⟨m,u⟩ := mem_inter.mp wm; obtain ⟨ne,h⟩ := cl w m
        refine ⟨ne,h.imp id ?_⟩; rintro ⟨a,am,b,bm,e⟩
        obtain ⟨l,r⟩ := cap w u e (cl a am).1 (cl b bm).1
        exact ⟨a,mem_inter.mpr ⟨am,l⟩,b,mem_inter.mpr ⟨bm,r⟩,e⟩
    · rintro ⟨D,dm,le⟩; obtain ⟨ts,cl⟩ := (mem_filter.mp dm).2; exact ⟨_,le,D,construct D cl,ts⟩
  refine ⟨fun D => ⟨construct D,fun h => (inv h).1⟩,budget,?_⟩; constructor
  · rintro ⟨D,dm⟩ empty; obtain ⟨ts,cl⟩ := (mem_filter.mp dm).2; exact (cl _ (ts empty)).1 rfl
  · intro no; refine ⟨U,mem_filter.mpr ⟨mem_powerset.mpr Subset.rfl,?_,?_⟩⟩
    · intro t m; exact (fact t).2 ⟨fun e => no (e ▸ m),t,m,List.infix_refl _⟩
    · intro w m; have ne := ((fact w).1 m).1; refine ⟨ne,?_⟩; cases w with
      | nil => contradiction
      | cons a w => cases w with
        | nil => exact Or.inl ⟨_,rfl⟩
        | cons b w => have z := cap _ m (show a::b::w=[a]++(b::w) from rfl) (by simp) (by simp)
                      exact Or.inr ⟨_,z.1,_,z.2,rfl⟩

end WordDirectory
