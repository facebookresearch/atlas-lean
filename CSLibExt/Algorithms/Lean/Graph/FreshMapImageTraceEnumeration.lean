/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Mathlib.Data.Finset.Powerset
public import Mathlib.Data.Fintype.Pi
public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Tactic

/-! # Exact history counts for refreshed successor tables -/

@[expose] public section
namespace MapTrace
open Finset

/-- **The one-step fiber counts full successor tables giving precisely the target image.**
Rows outside the active input set still contribute to the count of full tables.

Source: S. Arora and B. Barak, Computational Complexity: A Modern Approach, 8 January 2007
draft, §7.1, probabilistic machines, p. 116,
<https://theory.cs.princeton.edu/complexity/book.pdf>. The text supplies finite random
choices. Defined here. -/
def fiber {Q : Type*} [Fintype Q] [DecidableEq Q] (S T : Finset Q) :=
  (univ.filter (fun f : Q → Q => S.image f=T)).card

/-- **The endpoint applies a fresh table to the whole active subset at each clock.**
The table sequence is supplied separately from the initial subset.

Source: S. Arora and B. Barak, Computational Complexity: A Modern Approach, 8 January 2007
draft, §7.1, probabilistic machines, p. 116,
<https://theory.cs.princeton.edu/complexity/book.pdf>. The book supplies probabilistic
transitions. Defined here. -/
def reach {Q : Type*} [DecidableEq Q] (S : Finset Q) (g : Nat → Q → Q) : Nat → Finset Q
  | 0 => S | k+1 => (reach S g k).image (g k)

/-- **Image containment gives an exact triangular count for every trajectory of active sets.**
For a finite state space of size $N$, exactly $|T|^{|S|}N^{N-|S|}$ full tables send
all of $S$ into $T$. Subtracting the exact-image counts on the proper subsets of
$T$ gives its own exact-image count. For a prescribed calendar of sets the number
of full table sequences is the product of these exact-image counts on successive
steps. Each counted sequence really follows the calendar from its initial set;
off-trace rows and empty images are not removed from the sample space.

Source: S. Arora and B. Barak, Computational Complexity: A Modern Approach, 8 January 2007
draft, §7.1, probabilistic machines, p. 116,
<https://theory.cs.princeton.edu/complexity/book.pdf>. The book gives probabilistic
computation. The full-table experiment is local. Proved here. -/
theorem histories {Q : Type*} [Fintype Q] [DecidableEq Q] (n : Nat) (W : Nat → Finset Q) :
    let N := Fintype.card Q
    let inside := fun S T : Finset Q => T.card^S.card*N^(N-S.card)
    let law := fun (g : Fin n → Q → Q) => ∀ i : Fin n,(W i).image (g i)=W (i.val+1)
    (∀ S T : Finset Q,inside S T=∑ V ∈ T.powerset,fiber S V) ∧
    (∀ S T : Finset Q,fiber S T=inside S T-∑ V ∈ T.powerset.erase T,fiber S V) ∧
    (univ.filter law).card=(∏ i : Fin n,fiber (W i) (W (i.val+1))) ∧
    (∀ g : Nat → Q → Q,law (fun i => g i) ↔ ∀ k≤n,reach (W 0) g k=W k) := by
  classical
  intro N inside law
  have split (S T : Finset Q) : inside S T=∑ V ∈ T.powerset,fiber S V := by
    let C := univ.filter (fun f : Q → Q => S.image f ⊆ T)
    let rows (x : Q) := if x ∈ S then T else univ
    have eq : C=Fintype.piFinset rows := by ext f; simp [C,rows,Fintype.mem_piFinset]; grind
    have size : C.card=inside S T := by
      have out : univ.filter (fun x : Q => x ∉ S)=Sᶜ := by ext; simp
      rw [eq,Fintype.card_piFinset]; simp [rows,apply_ite,prod_ite,inside,N,out,card_compl]
    rw [←size]; rw [card_eq_sum_card_fiberwise (f:=fun f : Q → Q => S.image f) (t:=T.powerset)
      (fun f m => mem_powerset.mpr (mem_filter.mp m).2)]
    apply sum_congr rfl; intro V vm; unfold fiber; congr 1; ext f; simp; grind
  have sub (S T : Finset Q) : fiber S T=inside S T-∑ V ∈ T.powerset.erase T,fiber S V := by
    have e := add_sum_erase T.powerset (fiber S) (mem_powerset.mpr (Subset.rfl : T ⊆ T))
    rw [←split] at e; omega
  have shape : univ.filter law=Fintype.piFinset
      (fun i : Fin n => univ.filter (fun f : Q → Q => (W i).image f=W (i.val+1))) := by
    ext g; simp [law,Fintype.mem_piFinset]
  refine ⟨split,sub,by rw [shape,Fintype.card_piFinset]; rfl,?_⟩; intro g; constructor
  · intro h k le; induction k with
    | zero => rfl
    | succ k ih => exact (by rw [reach,ih (by omega)]; exact h ⟨k,by omega⟩)
  · intro h i; have hi := h (i.val+1) (by have := i.isLt; omega)
    rw [reach,h i.val (by omega)] at hi; exact hi

end MapTrace
