/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Mathlib.Data.Finset.Card
public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Tactic

/-! # Value transcripts of running records in permutation seeds -/

@[expose] public section
namespace RecordValues
open Finset

/-- **A reported ceiling is one plus the largest rank seen, or zero before the first item.**

Source: S. Arora and B. Barak, Computational Complexity: A Modern Approach, 8 January 2007
draft, §7.1, finite random computations, p. 116,
<https://theory.cs.princeton.edu/complexity/book.pdf>. The source supplies finite random
choices. The record transcript is local. Defined here. -/
def trace (h : Nat) : List Nat → List Nat
  | [] => [] | a::l => max h (a+1)::trace (max h (a+1)) l

/-- **A forced rise has one choice while a plateau can take any unused rank below its ceiling.**
The parameters are population size, the number already used, and the current ceiling.
Infeasible decreases, ranks outside the population and exhausted plateaus give zero.

Source: S. Arora and B. Barak, Computational Complexity: A Modern Approach, 8 January 2007
draft, §7.1, finite random computations, p. 116,
<https://theory.cs.princeton.edu/complexity/book.pdf>. The book gives finite random paths. The
transcript count is local. Defined here. -/
def ways (n : Nat) (k h : Nat) : List Nat → Nat
  | [] => 1
  | v::l => if h≤v ∧ v≤n then (if v=h then h-k else 1)*ways n (k+1) v l else 0

private def histories (U : Finset Nat) (h : Nat) : List Nat → Finset (List Nat)
  | [] => {[]}
  | v::l => (U.filter (fun a => max h (a+1)=v)).biUnion
      (fun a => (histories (U.erase a) v l).image (a::·))

/-- **The product of the record slack factors counts exactly the seeds with the stated maxima.**
For a length-$n$ report the matching lists are permutations of all ranks below $n$;
shorter reports count distinct prefixes, not complete permutations. The numeric
values of both the records and the plateaus enter the product.

Source: S. Arora and B. Barak, Computational Complexity: A Modern Approach, 8 January 2007
draft, §7.1, finite random computations, p. 116,
<https://theory.cs.princeton.edu/complexity/book.pdf>. The text supplies finite random
computation. The record-value fibers are local. Proved here. -/
theorem census (n : Nat) (v : List Nat) : ∃ W : Finset (List Nat),
    (∀ w,w ∈ W ↔ w.Nodup ∧ (∀ a ∈ w,a<n) ∧ trace 0 w=v) ∧ W.card=ways n 0 0 v := by
  classical
  have spec (U : Finset Nat) h l w : w ∈ histories U h l ↔
      w.Nodup ∧ (∀ a ∈ w,a ∈ U) ∧ trace h w=l := by
    induction l generalizing U h w with
    | nil => cases w <;> simp [histories,trace]
    | cons t ts ih =>
      constructor
      · intro m; obtain ⟨a,am,vm⟩ := mem_biUnion.mp m
        obtain ⟨u,um,rfl⟩ := mem_image.mp vm; obtain ⟨nd,memb,tr⟩ := (ih ..).1 um
        obtain ⟨au,eq⟩ := mem_filter.mp am
        exact ⟨List.nodup_cons.mpr ⟨fun hm => (mem_erase.mp (memb _ hm)).1 rfl,nd⟩,
          by simpa using And.intro au (fun i m => (mem_erase.mp (memb i m)).2),
          by simp [trace,eq,tr]⟩
      · rintro ⟨nd,memb,tr⟩; cases w with
        | nil => simp [trace] at tr
        | cons a w => obtain ⟨eq,e⟩ := List.cons.inj tr
                      apply mem_biUnion.mpr; refine ⟨a,mem_filter.mpr ⟨memb a (by simp),eq⟩,?_⟩
                      apply mem_image_of_mem; apply (ih ..).2
                      obtain ⟨no,nd⟩ := List.nodup_cons.mp nd; rw [eq] at e
                      exact ⟨nd,fun i m => mem_erase.mpr ⟨fun h => no (h ▸ m),
                        memb i (by simp [m])⟩,e⟩
  have count (l : List Nat) (U : Finset Nat) (h : Nat) (hn : h≤n) (sub : U ⊆ range n)
      (used : range n \ U ⊆ range h) : (histories U h l).card=ways n (n-U.card) h l := by
    induction l generalizing U h with
    | nil => simp [histories,ways]
    | cons v l ih =>
      let M := U.filter (fun a => max h (a+1)=v)
      have dis : (↑M : Set Nat).PairwiseDisjoint
          (fun a => (histories (U.erase a) v l).image (a::·)) := by
        intro a _ b _ diff; apply disjoint_left.mpr; intro w ma mb
        obtain ⟨x,_,rfl⟩ := mem_image.mp ma; obtain ⟨y,_,e⟩ := mem_image.mp mb
        exact diff (List.cons.inj e).1.symm
      rw [histories,card_biUnion dis,ways]
      have au {a} (m : a ∈ M) := (mem_filter.mp m).1
      have bounds {a} (m : a ∈ M) : h≤v ∧ v≤n := by
        have e := (mem_filter.mp m).2; have z := mem_range.mp (sub (au m)); omega
      by_cases legal : h≤v ∧ v≤n
      · rw [ite_eq_left legal]; change (∑ a ∈ M,_)=_
        rw [sum_congr rfl (g:=fun _ => ways n (n-U.card+1) v l) ?_,sum_const,nsmul_eq_mul]
        · congr 1; split_ifs with equal
          · subst v; have meq : M=range h \ (range n \ U) := by
              ext a; simp only [M,mem_filter,mem_sdiff,mem_range]; constructor <;> rintro ⟨x,y⟩
              · exact ⟨by omega,fun t => t.2 x⟩
              · exact ⟨by by_contra no; exact y ⟨by omega,no⟩,by omega⟩
            rw [meq,card_sdiff_of_subset used,card_sdiff_of_subset sub]; simp
          · have one : M={v-1} := by
              ext a; simp only [M,mem_filter,mem_singleton]; constructor
              · rintro ⟨_,eq⟩; omega
              · rintro rfl; refine ⟨?_,by omega⟩; by_contra no
                have m := used (mem_sdiff.mpr ⟨mem_range.mpr (by omega),no⟩); simp at m; omega
            simp [one]
        · intro a m; rw [card_image_of_injective _ List.cons_injective,ih]
          · have c := card_le_card sub; have pos := card_pos.mpr ⟨a,au m⟩
            rw [card_erase_of_mem (au m)]; simp at c; congr 1; omega
          · exact legal.2
          · exact (erase_subset ..).trans sub
          · intro k km; obtain ⟨kn,no⟩ := mem_sdiff.mp km
            by_cases ka : k=a
            · have eq := (mem_filter.mp m).2; apply mem_range.mpr; omega
            · exact mem_range.mpr ((mem_range.mp (used (mem_sdiff.mpr
                ⟨kn,fun inn => no (mem_erase.mpr ⟨ka,inn⟩)⟩))).trans_le legal.1)
      · have empty : M=∅ := eq_empty_iff_forall_notMem.mpr (fun _ m => legal (bounds m))
        change (∑ a ∈ M,_)=_; simp [empty,legal]
  refine ⟨histories (range n) 0 v,fun w => by simpa using spec (range n) 0 v w,?_⟩
  simpa using count v (range n) 0 (by omega) Subset.rfl (by simp)

end RecordValues
