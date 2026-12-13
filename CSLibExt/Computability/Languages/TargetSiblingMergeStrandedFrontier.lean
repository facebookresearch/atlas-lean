/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Mathlib.Data.Finset.Card
public import Mathlib.Logic.Relation
import Mathlib.Tactic

/-! # Tie independence of sibling-restricted greedy merges -/

@[expose] public section
namespace SiblingMerge
open Finset Relation

/-- **A proposed sibling pair must be present and must be two lightest live nodes, ties allowed.**
The parent is not already live. Other equally light nodes may remain in the queue.

Source: J. Erickson, Models of Computation, Spring 2018, updated 28 December 2018, Lecture 5,
§5.8, ordered binary parse shapes, p. 15,
<https://jeffe.cs.illinois.edu/teaching/algorithms/models/all-models.pdf>. The lecture
describes binary forks. The target-restricted merge test is local. Defined here. -/
def ready {I : Type*} [DecidableEq I] (child : Finset I) (parent : I) (w : I → Nat)
    (S : Finset I) :=
  child ⊆ S ∧ parent ∉ S ∧ ∀ x ∈ child,∀ y ∈ S \ child,w x≤w y

/-- **Every maximal target-compatible sequence strands exactly the same set of named roots.**
Each target fork has two distinct children. Different forks have disjoint child
sets and distinct parent names. Each parent weight is at least either child's
weight, as for nonnegative subtree sums. From any finite frontier, merge only
ready sibling pairs. A terminal frontier exists, and two reachable terminal
frontiers are identical, even when neither is a single root. Thus no tie choice
can repair a target that some maximal sequence fails to build.

Source: J. Erickson, Models of Computation, Spring 2018, updated 28 December 2018, Lecture 5,
§5.8, ordered binary parse shapes, p. 15,
<https://jeffe.cs.illinois.edu/teaching/algorithms/models/all-models.pdf>. The lecture
supplies binary parses. Read for greedy merging: the base ATLAS Huffman implementation.
Historical credit: D. A. Huffman, "A Method for the Construction of Minimum-Redundancy Codes"
(1952) (not read; unverified). The stranded-frontier result is local. Proved here. -/
theorem terminal {I K : Type*} [DecidableEq I] (C : K → Finset I) (P : K → I) (w : I → Nat)
    (two : ∀ k, (C k).card = 2) (distinct : Function.Injective P)
    (separate : ∀ k l, k ≠ l → Disjoint (C k) (C l)) (grow : ∀ k x, x ∈ C k → w x ≤ w (P k))
    (S : Finset I) :
    let merge := fun (A : Finset I) k => insert (P k) (A \ C k)
    let step := fun A B => ∃ k,ready (C k) (P k) w A ∧ B=merge A k
    ∃! T,ReflTransGen step S T ∧ ∀ U,¬step T U := by
  classical
  intro merge step
  have keep {A k l} (rk : ready (C k) (P k) w A) (rl : ready (C l) (P l) w A) (kl : k≠l) :
      ready (C k) (P k) w (merge A l) := by
    have dis := disjoint_left.mp (separate k l kl)
    refine ⟨fun x m => mem_insert_of_mem (mem_sdiff.mpr ⟨rk.1 m,dis m⟩),?_,?_⟩
    · intro m; rcases mem_insert.mp m with eq|old
      · exact kl (distinct eq)
      · exact rk.2.1 (mem_sdiff.mp old).1
    · intro x xm y ym; obtain ⟨live,notc⟩ := mem_sdiff.mp ym
      rcases mem_insert.mp live with rfl|old
      · obtain ⟨z,zm⟩ := card_pos.mp (show 0<(C l).card by rw [two]; decide)
        exact (rk.2.2 x xm z (mem_sdiff.mpr ⟨rl.1 zm,fun h => dis h zm⟩)).trans (grow l z zm)
      · exact rk.2.2 x xm y (mem_sdiff.mpr ⟨(mem_sdiff.mp old).1,notc⟩)
  have diamond A B D (left : step A B) (right : step A D) :
      ∃ F,ReflGen step B F ∧ ReflTransGen step D F := by
    obtain ⟨k,rk,rfl⟩ := left; obtain ⟨l,rl,rfl⟩ := right
    by_cases eq : k=l; · subst l; exact ⟨_,.refl,.refl⟩
    have pk : P k ∉ C l := fun m => rk.2.1 (rl.1 m)
    have pl : P l ∉ C k := fun m => rl.2.1 (rk.1 m)
    have comm : merge (merge A k) l=merge (merge A l) k := by
      ext i; simp only [merge,mem_insert,mem_sdiff]; grind
    exact ⟨_,.single ⟨l,keep rl rk (Ne.symm eq),rfl⟩,.single ⟨k,keep rk rl eq,comm⟩⟩
  have down {A B} (s : step A B) : B.card<A.card := by
    obtain ⟨k,rk,rfl⟩ := s; have h : P k ∉ A \ C k := fun m => rk.2.1 (mem_sdiff.mp m).1
    rw [show (merge A k).card=(A \ C k).card+1 from card_insert_of_notMem h,
      card_sdiff_of_subset rk.1,two]; have sz := card_le_card rk.1; rw [two] at sz; omega
  have stop A : ∃ T,ReflTransGen step A T ∧ ∀ U,¬step T U := by
    generalize hn : A.card=n; induction n using Nat.strong_induction_on generalizing A with
    | ind n ih =>
      by_cases next : ∃ B,step A B
      · obtain ⟨B,s⟩ := next; obtain ⟨T,path,end'⟩ := ih B.card (hn ▸ down s) B rfl
        exact ⟨T,path.head s,end'⟩
      · exact ⟨A,.refl,fun U s => next ⟨U,s⟩⟩
  obtain ⟨T,st,end'⟩ := stop S; refine ⟨T,⟨st,end'⟩,?_⟩; rintro U ⟨su,fin⟩
  obtain ⟨V,uv,tv⟩ := church_rosser diamond su st
  exact ((reflTransGen_iff_eq fin).1 uv).symm.trans ((reflTransGen_iff_eq end').1 tv)

end SiblingMerge
