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

/-! # Pair-size tests for one faulty name -/

@[expose] public section
namespace PoolFault
open Finset

/-- **A suspect's signature lists precisely the probes that include it.**
Membership of the unique faulty suspect is the response bit. A family of distinct
signatures is a decodable population. Only tests numbered below the budget may be
used, and at most two signatures may contain any one test number.

Source: S. Arora and B. Barak, Computational Complexity: A Modern Approach, 8 January 2007
draft, Chapter 11, decision trees and input queries, pp. 211–212,
<https://theory.cs.princeton.edu/complexity/book.pdf>. The text supplies input queries. The
size-two restriction is local. Defined here. -/
def Fits (k : Nat) (S : Finset (Finset Nat)) :=
  (∀ s ∈ S,s ⊆ range k) ∧ ∀ j, (S.filter (fun s => j ∈ s)).card≤2

/-- **A budget of $k$ pair-size tests distinguishes exactly up to $1+k+\lfloor k/2\rfloor$ names.**
The population may include a name tested nowhere. The upper limit is attainable
also for odd budgets and remains valid when some tests are empty or have one name.

Source: S. Arora and B. Barak, Computational Complexity: A Modern Approach, 8 January 2007
draft, Chapter 11, decision trees and input queries, pp. 211–212,
<https://theory.cs.princeton.edu/complexity/book.pdf>. The book gives the binary query model.
The pair-size capacity is local. Proved here. -/
theorem capacity (k n : Nat) : (∃ S : Finset (Finset Nat),Fits k S ∧ S.card=n) ↔ n≤1+k+k/2 := by
  classical
  constructor
  · rintro ⟨S,fit,rfl⟩
    have cost : (∑ s ∈ S,s.card)≤2*k := by
      calc ∑ s ∈ S,s.card = ∑ s ∈ S,∑ j ∈ range k,if j ∈ s then 1 else 0 := by
             apply sum_congr rfl; intro s sm; rw [sum_boole]; simp only [Nat.cast_id]
             congr 1; ext j; simp only [mem_filter]; exact ⟨fun h => ⟨fit.1 s sm h,h⟩,And.right⟩
           _ = ∑ j ∈ range k,(S.filter (fun s => j ∈ s)).card := by rw [sum_comm]; simp [sum_boole]
           _ ≤ ∑ _ ∈ range k,2 := sum_le_sum (fun j _ => fit.2 j)
           _ = _ := by simp [mul_comm]
    have empty : (S.filter (fun s => s=∅)).card≤1 := by
      simpa using card_le_card (show S.filter (fun s => s=∅) ⊆ {∅} from fun s m =>
        mem_singleton.mpr (mem_filter.mp m).2)
    have single : (S.filter (fun s => s.card=1)).card≤k := by
      have sub : S.filter (fun s => s.card=1) ⊆ (range k).powersetCard 1 := by
        intro s m; exact mem_powersetCard.mpr ⟨fit.1 _ (mem_filter.mp m).1,(mem_filter.mp m).2⟩
      simpa using card_le_card sub
    have point s (_ : s ∈ S) : 2≤s.card+2*(if s=∅ then 1 else 0)+(if s.card=1 then 1 else 0) := by
      by_cases e : s=∅; · simp [e]
      have pos := card_pos.mpr (nonempty_iff_ne_empty.mpr e); split_ifs <;> omega
    have bound := sum_le_sum point
    simp only [sum_add_distrib,←mul_sum,sum_boole,sum_const,smul_eq_mul,Nat.cast_id] at bound
    omega
  · intro hk
    let one := (range k).image (fun i => ({i} : Finset Nat))
    let pair := fun i => ({2*i,2*i+1} : Finset Nat)
    let two := (range (k/2)).image pair
    have pairSize i : (pair i).card=2 := card_pair (by omega)
    have dis : Disjoint one two := by
      apply disjoint_left.mpr; intro s sm tm
      obtain ⟨i,_,rfl⟩ := mem_image.mp sm; obtain ⟨j,_,h⟩ := mem_image.mp tm
      have eq := congrArg card h; rw [pairSize,card_singleton] at eq; omega
    have pinj : Function.Injective pair := by
      intro a b h; have mem : 2*a ∈ pair b := h ▸ mem_insert_self ..
      simp [pair] at mem; omega
    let C := insert ∅ (one ∪ two)
    have csize : C.card=1+k+k/2 := by
      have e : ∅ ∉ one ∪ two := by
        rintro m; rcases mem_union.mp m with v|v
        · obtain ⟨_,_,h⟩ := mem_image.mp v; simp at h
        · obtain ⟨i,_,h⟩ := mem_image.mp v; have eq := congrArg card h; simp [pairSize] at eq
      rw [show C.card=(one ∪ two).card+1 from card_insert_of_notMem e,card_union_of_disjoint dis]
      simp [one,two,card_image_of_injective _ pinj,card_image_of_injective _ singleton_injective]
      omega
    have fitC : Fits k C := by
      constructor
      · intro s m; rcases mem_insert.mp m with rfl|m; · simp
        rcases mem_union.mp m with v|v
        · obtain ⟨i,im,rfl⟩ := mem_image.mp v; simpa using im
        · obtain ⟨i,im,rfl⟩ := mem_image.mp v; have lt := mem_range.mp im
          intro j jm; simp [pair] at jm; apply mem_range.mpr; omega
      · intro j; apply (card_le_card (t:= { {j},pair (j/2) }) ?_).trans (card_le_two ..)
        intro s sm; obtain ⟨m,js⟩ := mem_filter.mp sm
        rcases mem_insert.mp m with rfl|m; · simp at js
        rcases mem_union.mp m with v|v
        · obtain ⟨i,_,rfl⟩ := mem_image.mp v; obtain rfl := mem_singleton.mp js; simp
        · obtain ⟨i,_,rfl⟩ := mem_image.mp v; simp [pair] at js
          have eq : i=j/2 := by omega
          exact mem_insert_of_mem (mem_singleton.mpr (congrArg pair eq))
    obtain ⟨S,sub,sz⟩ := exists_subset_card_eq (show n≤C.card by omega)
    exact ⟨S,⟨fun s m => fitC.1 s (sub m),fun j =>
      (card_le_card (filter_subset_filter _ sub)).trans (fitC.2 j)⟩,sz⟩

end PoolFault
