/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Mathlib.Data.Finset.Powerset
public import Mathlib.Data.List.Count
public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Tactic

/-! # Inverting restriction-menu observations of random priorities -/

@[expose] public section
namespace MenuRank
open Finset

/-- **A priority scan returns its first eligible label, with the candidate always eligible.**
The second argument lists labels suppressed from the menu. When the candidate is
absent from a list, that list supplies no win for it.

Source: S. Arora and B. Barak, Computational Complexity: A Modern Approach, 8 January 2007
draft, §7.1, finite random choices, p. 116,
<https://theory.cs.princeton.edu/complexity/book.pdf>. The text gives finite random
experiments. This scan is local. Defined here. -/
def wins {I : Type*} [DecidableEq I] (a : I) (S : Finset I) : List I → Bool
  | [] => false | x::w => if x=a then true else if x ∈ S then wins a S w else false

/-- **The predecessor set contains the labels read before the first occurrence of the candidate.**

Source: S. Arora and B. Barak, Computational Complexity: A Modern Approach, 8 January 2007
draft, §7.1, finite random choices, p. 116,
<https://theory.cs.princeton.edu/complexity/book.pdf>. The source supplies finite random
paths. This prefix record is local. Defined here. -/
def before {I : Type*} [DecidableEq I] (a : I) : List I → Finset I
  | [] => ∅ | x::w => if x=a then ∅ else insert x (before a w)

/-- **All menu win counts determine exactly the per-label predecessor-set histograms.**
The finite list of priority orders gives one equally weighted seed per entry. Repeated
orders are allowed. With a label as candidate, its win count on a menu is the sum
of its predecessor counts over subsets of the suppressed labels. Subtract proper
subsets to recover each exact count. The histograms do not in general recover the
joint distribution of orders: two distinct two-seed profiles on four labels give
identical counts on every named menu.

Source: S. Arora and B. Barak, Computational Complexity: A Modern Approach, 8 January 2007
draft, §7.1, finite random choices, p. 116,
<https://theory.cs.princeton.edu/complexity/book.pdf>. The source supplies finite sampling.
The identification and ambiguity example are local. Proved here. -/
theorem inverse {I : Type*} [DecidableEq I] (P Q : List (List I)) :
    let edge := fun (L : List (List I)) a S => L.countP (fun w => decide (a ∈ w ∧ before a w=S))
    let tally := fun (L : List (List I)) a S => L.countP (wins a S)
    (∀ a S,edge P a S=tally P a S-∑ T ∈ S.powerset.erase S,edge P a T) ∧
      ((∀ a S,tally P a S=tally Q a S) ↔ ∀ a S,edge P a S=edge Q a S) ∧
      (let R : List (List (Fin 4)) := [[0,1,2,3],[1,0,3,2]]
       let D : List (List (Fin 4)) := [[0,1,3,2],[1,0,2,3]]
       ¬R.Perm D ∧ ∀ a S,R.countP (wins a S)=D.countP (wins a S)) := by
  classical
  intro edge tally
  have scan (a : I) S w : wins a S w=true ↔ a ∈ w ∧ before a w ⊆ S := by
    induction w with
    | nil => simp [wins]
    | cons x w ih => by_cases e : x=a
                     · subst x; simp [wins,before]
                     · have ne := Ne.symm e; by_cases sup : x ∈ S <;>
                         simp [wins,before,e,ne,sup,ih,Finset.insert_subset_iff]
  have sum (L : List (List I)) a S : tally L a S=∑ T ∈ S.powerset,edge L a T := by
    induction L with
    | nil => simp [tally,edge]
    | cons w L ih =>
      have add T : edge (w::L) a T=edge L a T+(if a ∈ w ∧ before a w=T then 1 else 0) := by
        simp only [edge,List.countP_cons,decide_eq_true_eq]
      simp only [add,sum_add_distrib]; rw [show tally (w::L) a S=tally L a S+
          (if wins a S w then 1 else 0) from List.countP_cons]; rw [ih]; congr 1
      by_cases present : a ∈ w
      · simp only [present,true_and,scan]; rw [sum_boole]; by_cases m : before a w ⊆ S
        · have eq : S.powerset.filter (fun T => before a w=T)={before a w} := by
            ext; simp; grind
          simp [m,eq]
        · have eq : S.powerset.filter (fun T => before a w=T)=∅ := by ext; simp; grind
          simp [m,eq]
      · simp [present,scan]
  have rec' (L : List (List I)) a S :
      edge L a S=tally L a S-∑ T ∈ S.powerset.erase S,edge L a T := by
    rw [sum,←sum_erase_add _ _ (show S ∈ S.powerset by simp)]; omega
  refine ⟨rec' P,⟨?_,?_⟩,?_⟩
  · intro h a S; induction S using Finset.strongInductionOn with | _ S ih =>
      rw [rec' P a S,rec' Q a S,h]; congr 1; apply sum_congr rfl; intro T tm
      have v := mem_erase.mp tm
      exact ih T (Finset.ssubset_iff_subset_ne.mpr ⟨mem_powerset.mp v.2,v.1⟩)
  · intro h a S; rw [sum,sum]; exact sum_congr rfl (fun T _ => h a T)
  · decide

end MenuRank
