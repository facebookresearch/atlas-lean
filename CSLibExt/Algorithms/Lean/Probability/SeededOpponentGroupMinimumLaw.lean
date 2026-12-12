/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Mathlib.Data.Fintype.Powerset
public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Tactic

/-! # Group opening ranks in a uniform seeding -/

@[expose] public section
namespace SeedMin
open Finset

/-- **A seeding in rank order announces the group name only for its first slot.**
Later slots of an opened group produce an anonymous token. In a knockout bracket
the first slot from an opposing subbracket holds its strongest possible opponent.

Source: S. Arora and B. Barak, Computational Complexity: A Modern Approach, 8 January 2007
draft, §7.1, finite probabilistic computation paths, p. 116,
<https://theory.cs.princeton.edu/complexity/book.pdf>. The textbook supplies finite random
paths. This ordered seeding report is local. Defined here. -/
def log {G I : Type*} [DecidableEq G] (group : I → G) : Finset G → List I → List (Option G)
  | _,[] => []
  | O,i::v => (if group i ∈ O then none else some (group i))::log group (insert (group i) O) v

/-- **The seeding recurrence tracks group capacities, open names, and occupied ranks.**
A fresh opening uses any of its group's slots. An anonymous step uses an opened
slot not assigned earlier. Exhausting the requested report must exhaust all ranks.

Source: S. Arora and B. Barak, Computational Complexity: A Modern Approach, 8 January 2007
draft, §7.1, finite probabilistic computation paths, p. 116,
<https://theory.cs.princeton.edu/complexity/book.pdf>. The book gives finite sample paths. The
rank-counting recurrence is local. Defined here. -/
def ways {G : Type*} [DecidableEq G] (n : Nat) (size : G → Nat) :
    Finset G → Nat → List (Option G) → Nat
  | _,k,[] => if k=n then 1 else 0
  | O,k,none::s => ((∑ g ∈ O,size g)-k)*ways n size O (k+1) s
  | O,k,some g::s => if g ∈ O then 0 else size g*ways n size (insert g O) (k+1) s

/-- **The opening ranks have an exact joint numerator for sampling slots without replacement.**
A full seeding is a list of all named slots with no repetition, ordered from strongest
to weakest. At an anonymous step the number of available slots depends only on the
opened groups and the rank, not on where previous ranks went. Consequently the same
recurrence counts every fiber, including impossible or incomplete opening schedules.
Uniform seeding divides this count by the factorial of the number of slots.

Source: S. Arora and B. Barak, Computational Complexity: A Modern Approach, 8 January 2007
draft, §7.1, finite probabilistic computation paths, p. 116,
<https://theory.cs.princeton.edu/complexity/book.pdf>. The source supplies finite random
choices. The opening-rank law is local. Proved here. -/
theorem census {G I : Type*} [DecidableEq G] [Fintype I] [DecidableEq I] (g : I → G)
    (s : List (Option G)) :
    let size := fun b => (univ.filter (fun i => g i=b)).card
    ∃ W : Finset (List I),(∀ w,w ∈ W ↔ w.Nodup ∧ w.toFinset=univ ∧ log g ∅ w=s) ∧
      W.card=ways (Fintype.card I) size ∅ 0 s := by
  classical
  intro size; let n := Fintype.card I
  have aux (s : List (Option G)) (U : Finset I) (O : Finset G) (ok : ∀ i,i ∉ U → g i ∈ O) :
      ∃ W : Finset (List I),(∀ w,w ∈ W ↔ w.Nodup ∧ w.toFinset=U ∧ log g O w=s) ∧
        W.card=ways n size O (n-U.card) s := by
    induction s generalizing U O with
    | nil => refine ⟨if U=∅ then {[]} else ∅,?_,?_⟩
             · intro w; cases w with
               | nil => by_cases h : U=∅ <;> simp [h,log,eq_comm]
               | cons i v => split_ifs <;> simp [log]
             · have := card_le_univ U; change U.card ≤ n at this
               by_cases h : U=∅
               · simp [h,ways]
               · have diff : n-U.card≠n := by
                   have pos := card_pos.mpr (nonempty_iff_ne_empty.mpr h); omega
                 simp [h,diff,ways]
    | cons t ts ih =>
      let token (i : I) : Option G := if g i ∈ O then none else some (g i)
      let B := U.filter (fun i => token i=t)
      let next (i : I) := insert (g i) O
      have keep i : ∀ j,j ∉ U.erase i → g j ∈ next i := by
        intro j h; by_cases eq : j=i
        · subst j; exact mem_insert_self ..
        · exact mem_insert_of_mem (ok _ (fun m => h (mem_erase.mpr ⟨eq,m⟩)))
      let W i := (ih (U.erase i) (next i) (keep i)).choose
      have spec i := (ih (U.erase i) (next i) (keep i)).choose_spec
      refine ⟨B.biUnion (fun i => (W i).image (i::·)),?_,?_⟩
      · intro w; cases w with
        | nil => simp [log]
        | cons i w =>
          simp only [mem_biUnion,mem_image,List.cons.injEq]; constructor
          · rintro ⟨j,b,v,m,rfl,rfl⟩; obtain ⟨im,tok⟩ := mem_filter.mp b
            obtain ⟨nd,set,h⟩ := ((spec j).1 v).1 m
            refine ⟨List.nodup_cons.mpr ⟨?_,nd⟩,?_,?_⟩
            · intro jm; have e := List.mem_toFinset.mpr jm; rw [set] at e; simp at e
            · simp [set,insert_erase im]
            · exact congrArg₂ List.cons tok h
          · rintro ⟨nd,eq,h⟩; have im : i ∈ U := eq ▸ by simp
            change token i::log g (next i) w=t::ts at h
            refine ⟨i,mem_filter.mpr ⟨im,(List.cons.inj h).1⟩,w,((spec i).1 w).2 ?_,rfl,rfl⟩
            refine ⟨(List.nodup_cons.mp nd).2,?_,(List.cons.inj h).2⟩
            rw [←eq,List.toFinset_cons,erase_insert (by simpa using (List.nodup_cons.mp nd).1)]
      · rw [card_biUnion]; rotate_left
        · intro i _ j _ ne; apply disjoint_left.mpr; rintro w m h
          obtain ⟨v,_,rfl⟩ := mem_image.mp m
          obtain ⟨v,_,eq⟩ := mem_image.mp h; exact ne (List.cons.inj eq).1.symm
        simp only [card_image_of_injective _ List.cons_injective]
        have tick {i} (im : i ∈ U) : n-(U.erase i).card=n-U.card+1 := by
          rw [card_erase_of_mem im]; have z := card_pos.mpr ⟨i,im⟩
          have le := card_le_univ U; dsimp [n]; omega
        cases t with
        | some b =>
          by_cases was : b ∈ O
          · have empty : B=∅ := by ext i; simp [B,token]; grind
            simp [empty,ways,was]
          · have eq : B=univ.filter (fun i => g i=b) := by
              ext i; simp only [B,mem_filter,token,mem_univ,true_and]; by_cases m : g i ∈ O
              · simp [m]; grind
              · have im : i ∈ U := not_imp_comm.mp (ok i) m
                simp [m,im]
            have step i (m : i ∈ B) : (W i).card=ways n size (insert b O) (n-U.card+1) ts := by
              have gb := (mem_filter.mp (eq ▸ m)).2
              rw [(spec i).2,tick (mem_filter.mp m).1]; simp [next,gb]
            rw [sum_congr rfl step,sum_const,nsmul_eq_mul,ways,ite_eq_right was]; rw [eq]; rfl
        | none =>
          let opened := (univ : Finset I).filter (fun i => g i ∈ O)
          have sub : Uᶜ ⊆ opened := fun i m => mem_filter.mpr ⟨mem_univ _,ok i (mem_compl.mp m)⟩
          have eq : B=opened \ Uᶜ := by ext i; simp [B,opened,token,and_comm]
          have pop : opened.card=∑ b ∈ O,size b := by
            rw [←sum_card_fiberwise_eq_card_filter (univ : Finset I) O g]
          have step i (m : i ∈ B) : (W i).card=ways n size O (n-U.card+1) ts := by
            obtain ⟨im,tok⟩ := mem_filter.mp m
            have gb : g i ∈ O := by by_contra h; simp [token,h] at tok
            rw [(spec i).2,tick im]; simp [next,gb]
          rw [sum_congr rfl step,sum_const,nsmul_eq_mul,eq,card_sdiff_of_subset sub,
            pop,card_compl,ways]; rfl
  simpa [n] using aux s univ ∅ (by simp)

end SeedMin
