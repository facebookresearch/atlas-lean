/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Mathlib.Data.Fintype.Powerset
public import Mathlib.Data.Finset.Max
import Mathlib.Tactic

/-! # Three-letter consistency of pairwise word projections -/

@[expose] public section
namespace PairAmalgam
open Finset

/-- **A local ranking assigns distinct positions to the occurrences of its letters.**
The supplied comparison relation names which occurrence should occur first. A pair
projection is specified by all those comparisons on its two letter classes. Reusing
occurrence names across projections keeps different copies of the same letter apart.

Source: J. Erickson, Models of Computation, Spring 2018, updated 28 December 2018, Lecture 1,
§1.5, indexed word positions and subsequences, pp. 6–7,
<https://jeffe.cs.illinois.edu/teaching/algorithms/models/all-models.pdf>. The text supplies
indexed word positions. The joint ranking model is local. Defined here. -/
def Realizes {X A : Type*} (lab : X → A) (edge : X → X → Prop) (S : Finset A) (p : X → Nat) :=
  Set.InjOn p {x | lab x ∈ S} ∧ ∀ i,lab i ∈ S → ∀ j,lab j ∈ S → (edge i j ↔ p i<p j)

open scoped Classical in
/-- **A complete system of pair orders glues exactly when each three-letter restriction glues.**
The input is a finite occurrence set with comparable distinct occurrences, as read from
complete pair projections. No witness word is assumed. Under the local test the
number of required predecessors gives a canonical gapless global position. Every
other realization orders the occurrences in the same way, and hence yields the same
sequence of labels. Fewer than three distinct letters cause no exception.

Source: J. Erickson, Models of Computation, Spring 2018, updated 28 December 2018, Lecture 1,
§1.5, indexed word positions and subsequences, pp. 6–7,
<https://jeffe.cs.illinois.edu/teaching/algorithms/models/all-models.pdf>. The source gives
finite words. The three-letter consistency theorem is local. Proved here. -/
theorem glue {X A : Type*} [Fintype X] [Fintype A] (lab : X → A)
    (edge : X → X → Prop) :
    (∀ S : Finset A,S.card ≤ 3 → ∃ p,Realizes lab edge S p) ↔
      ∃ p : X → Nat,Realizes lab edge univ p ∧
        (∀ i,p i=(univ.filter (fun j => edge j i)).card) ∧
        (∀ i,p i<Fintype.card X) := by
  classical
  constructor
  · intro loc
    have triple (i j k : X) : ∃ p,Realizes lab edge ({lab i,lab j,lab k} : Finset A) p := by
      apply loc; have := card_insert_le (lab i) ({lab j,lab k} : Finset A)
      have := card_insert_le (lab j) ({lab k} : Finset A); simp only [card_singleton] at *; omega
    have trans {i j k} (e : edge i j) (f : edge j k) : edge i k := by
      obtain ⟨p,_,h⟩ := triple i j k
      have l := (h i (by simp) j (by simp)).1 e; have r := (h j (by simp) k (by simp)).1 f
      exact (h i (by simp) k (by simp)).2 (l.trans r)
    have irrefl i : ¬edge i i := by
      obtain ⟨p,_,h⟩ := triple i i i; simpa using (h i (by simp) i (by simp)).not
    have total {i j} (ne : i≠j) : edge i j ∨ edge j i := by
      obtain ⟨p,inj,h⟩ := triple i i j
      have neq : p i ≠ p j := fun eq => ne (inj (by simp) (by simp) eq)
      rcases lt_or_gt_of_ne neq with l|l
      · exact Or.inl ((h i (by simp) j (by simp)).2 l)
      · exact Or.inr ((h j (by simp) i (by simp)).2 l)
    let pred (i : X) := univ.filter (fun j => edge j i)
    let p := fun i => (pred i).card
    have lt {i j} (e : edge i j) : p i<p j := by
      apply card_lt_card; apply Finset.ssubset_iff_subset_ne.mpr; constructor
      · intro k km; exact mem_filter.mpr ⟨mem_univ _,trans (mem_filter.mp km).2 e⟩
      · intro same; have m : i ∈ pred j := mem_filter.mpr ⟨mem_univ _,e⟩
        rw [←same] at m; exact irrefl i (mem_filter.mp m).2
    refine ⟨p,⟨?_,?_⟩,fun _ => rfl,?_⟩
    · intro i _ j _ eq; by_contra ne; rcases total ne with l|l <;> have h := lt l <;> omega
    · intro i _ j _; refine ⟨lt,?_⟩; intro l; by_contra no
      have ne : i≠j := fun h => by subst j; omega
      exact (lt_asymm l (lt ((total ne).resolve_left no)))
    · intro i; rw [←Finset.card_univ]; apply card_lt_card; apply Finset.ssubset_iff_subset_ne.mpr
      exact ⟨subset_univ _,
        fun eq => irrefl i (mem_filter.mp (show i ∈ pred i from eq ▸ mem_univ _)).2⟩
  · rintro ⟨p,full,_,_⟩ S _; exact ⟨p,fun _ _ _ _ => full.1 (by simp) (by simp),
      fun i _ j _ => full.2 i (mem_univ _) j (mem_univ _)⟩

end PairAmalgam
