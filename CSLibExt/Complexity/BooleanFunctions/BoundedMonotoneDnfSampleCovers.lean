/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Mathlib.Data.Fintype.Powerset
import Mathlib.Tactic

/-! # Minimum monotone DNF covers of sparse labeled examples -/

@[expose] public section
namespace SampleTerms
open Finset

/-- **A feasible conjunction fits every member of its positive group and no negative example.**
The literals are unnegated; the group, the term and the negative rows may be empty.

Source: S. Arora and B. Barak, Computational Complexity: A Modern Approach, 8 January 2007
draft, §6.1, Boolean functions and circuits, pp. 101–102,
<https://theory.cs.princeton.edu/complexity/book.pdf>. The textbook supplies Boolean circuits.
The bounded-width group test is local. Defined here. -/
def Serves {I : Type*} (k : Nat) (N G : Finset (Finset I)) (T : Finset I) :=
  T.card ≤ k ∧ (∀ x ∈ G,T ⊆ x) ∧ ∀ y ∈ N,¬T ⊆ y

/-- **A bounded monotone DNF accepts all positive rows and rejects all negative rows.**
A term fires when all of its selected variables occur in the input row.

Source: S. Arora and B. Barak, Computational Complexity: A Modern Approach, 8 January 2007
draft, §6.1, Boolean functions and circuits, pp. 101–102,
<https://theory.cs.princeton.edu/complexity/book.pdf>. The source supplies conjunctions and
Boolean functions. This fitting criterion is local. Defined here. -/
def Fits {I : Type*} (k : Nat) (N P : Finset (Finset I)) (D : Finset (Finset I)) :=
  (∀ T ∈ D,T.card ≤ k ∧ ∀ y ∈ N,¬T ⊆ y) ∧ ∀ x ∈ P,∃ T ∈ D,T ⊆ x

open scoped Classical in
/-- **A pivot-group recurrence decides every term budget and reconstructs a fitting DNF.**
Group positive rows that a single safe conjunction can cover. Its coordinates must
belong to every member of that group and intersect the complement of each negative
row. To spend one term, choose a feasible group containing a selected positive pivot
and solve the residual rows. This is exact at every budget, not just a sufficient
greedy rule; empty positives need no terms.

Source: S. Arora and B. Barak, Computational Complexity: A Modern Approach, 8 January 2007
draft, §6.1, Boolean functions and circuits, pp. 101–102,
<https://theory.cs.princeton.edu/complexity/book.pdf>. The source gives Boolean circuits. The
bounded sample cover optimum is local. Proved here. -/
theorem cover {I : Type*} [Fintype I] [DecidableEq I] (k : Nat) (N : Finset (Finset I)) :
    let groups := fun P : Finset (Finset I) => P.powerset.filter (fun G => ∃ T,Serves k N G T)
    let possible := fun P b => ∃ D : Finset (Finset I),Fits k N P D ∧ D.card ≤ b
    (∀ P G,G ∈ groups P ↔ G ⊆ P ∧ ∃ T : Finset I,T.card ≤ k ∧
      (∀ i ∈ T,∀ x ∈ G,i ∈ x) ∧ ∀ y ∈ N,∃ i ∈ T,i ∉ y) ∧
      (∀ P,possible P 0 ↔ P=∅) ∧ ∀ P b x,x ∈ P →
        (possible P (b+1) ↔ ∃ G ∈ groups P,x ∈ G ∧ possible (P \ G) b) := by
  classical
  intro groups possible
  constructor
  · intro P G; constructor
    · intro gm; obtain ⟨sub,T,size,inc,neg⟩ := mem_filter.mp gm
      refine ⟨mem_powerset.mp sub,T,size,fun i m x h => inc x h m,?_⟩
      intro y m; by_contra! miss; exact neg y m miss
    · rintro ⟨sub,T,size,inc,neg⟩; apply mem_filter.mpr
      refine ⟨mem_powerset.mpr sub,T,size,fun x m i h => inc i h x m,?_⟩
      intro y m all'; obtain ⟨i,im,no⟩ := neg y m; exact no (all' im)
  constructor
  · intro P; constructor
    · rintro ⟨D,fit,le⟩; have emp := card_eq_zero.mp (by omega : D.card=0); subst D
      apply eq_empty_iff_forall_notMem.mpr; intro x xm; obtain ⟨t,m,_⟩ := fit.2 x xm; simp at m
    · rintro rfl; exact ⟨∅,by simp [Fits],by simp⟩
  · intro P b x xm; constructor
    · rintro ⟨D,fit,le⟩; obtain ⟨T,m,fires⟩ := fit.2 x xm
      let G := P.filter (fun y => T ⊆ y)
      have safe := fit.1 T m
      refine ⟨G,mem_filter.mpr ⟨mem_powerset.mpr (filter_subset ..),T,safe.1,
        fun y ym => (mem_filter.mp ym).2,safe.2⟩,mem_filter.mpr ⟨xm,fires⟩,D.erase T,?_,?_⟩
      · refine ⟨fun t tm => fit.1 _ (mem_erase.mp tm).2,?_⟩; intro y ym
        obtain ⟨yp,yn⟩ := mem_sdiff.mp ym; obtain ⟨s,sm,sf⟩ := fit.2 y yp
        exact ⟨s,mem_erase.mpr ⟨fun e => yn (mem_filter.mpr ⟨yp,e ▸ sf⟩),sm⟩,sf⟩
      · rw [card_erase_of_mem m]; omega
    · rintro ⟨G,gm,xg,D,fit,le⟩; obtain ⟨_,T,size,hit,safe⟩ := mem_filter.mp gm
      refine ⟨insert T D,⟨?_,?_⟩,(card_insert_le ..).trans (by omega)⟩
      · intro t tm; rcases mem_insert.mp tm with rfl|m
        · exact ⟨size,safe⟩
        · exact fit.1 _ m
      · intro y ym; by_cases inside : y ∈ G
        · exact ⟨T,mem_insert_self ..,hit y inside⟩
        · obtain ⟨s,sm,sf⟩ := fit.2 _ (mem_sdiff.mpr ⟨ym,inside⟩)
          exact ⟨s,mem_insert_of_mem sm,sf⟩

end SampleTerms
