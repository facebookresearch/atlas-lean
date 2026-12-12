/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Mathlib.Data.Fintype.Perm
public import Mathlib.GroupTheory.Perm.Basic
public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Tactic

/-! # Shared random priorities on shrinking eligible menus -/

@[expose] public section
namespace PriorityPeel
open Finset Equiv

/-- **A menu winner is the unique least-priority eligible key.**
The same permutation of ranks is reused at every clock.

Source: S. Arora and B. Barak, Computational Complexity: A Modern Approach, 8 January 2007
draft, §7.1, probabilistic transitions, p. 116,
<https://theory.cs.princeton.edu/complexity/book.pdf>. The text supplies finite random
choices. Defined here. -/
def Wins {n : Nat} (p : Perm (Fin n)) (s : Finset (Fin n)) (a : Fin n) :=
  a ∈ s ∧ ∀ i ∈ s,p a ≤ p i

/-- **A prescribed shrinking trace removes its current winner before the next stage.**
Any additional keys may also be removed. The initial permissible set bounds the
first menu, and every target winner must actually be in its specified menu.

Source: S. Arora and B. Barak, Computational Complexity: A Modern Approach, 8 January 2007
draft, §7.1, probabilistic transitions, p. 116,
<https://theory.cs.princeton.edu/complexity/book.pdf>. The source gives finite probabilistic
choices. Defined here. -/
def Legal {n : Nat} (U : Finset (Fin n)) : List (Finset (Fin n) × Fin n) → Prop
  | [] => True | (S,a)::s => S ⊆ U ∧ a ∈ S ∧ Legal (S.erase a) s

open scoped Classical in
/-- **One common uniform priority has the fresh-choice product law on every legal winner trace.**
Menus may be chosen in response to earlier winners: only the realized menus on the
specified path are needed. The number of full rankings producing that path times
the product of its menu sizes equals $n!$. Thus the conditional next winner is
uniform in its menu, even though no new permutation is sampled. No assertion of
independence for overlapping menus that fail to shrink is made.

Source: S. Arora and B. Barak, Computational Complexity: A Modern Approach, 8 January 2007
draft, §7.1, probabilistic transitions, p. 116,
<https://theory.cs.princeton.edu/complexity/book.pdf>. The book supplies random computation.
The shrinking-menu law is local. Proved here. -/
theorem traceCount {n : Nat} (trace : List (Finset (Fin n) × Fin n)) (valid : Legal univ trace) :
    let hit := fun (p : Perm (Fin n)) => ∀ v ∈ trace,Wins p v.1 v.2
    (univ.filter hit).card*(trace.map (fun v => v.1.card)).prod=n.factorial := by
  classical
  intro hit
  let swapRank (a b : Fin n) (p : Perm (Fin n)) := (swap a b).trans p
  have invol (a b p) : swapRank a b (swapRank a b p)=p := by ext i; simp [swapRank]
  have part (U : Finset (Fin n)) (P : Finset (Perm (Fin n))) (S : Finset (Fin n)) (a : Fin n)
      (sub : S ⊆ U) (am : a ∈ S) (sym : ∀ x ∈ U,∀ y ∈ U,∀ p,p ∈ P ↔ swapRank x y p ∈ P) :
      (P.filter (fun p => Wins p S a)).card*S.card=P.card := by
    let F (i : Fin n) := P.filter (fun p => Wins p S i)
    have equal (b : Fin n) (bm : b ∈ S) : (F a).card=(F b).card := by
      have trans (x y : Fin n) (xm : x ∈ S) (ym : y ∈ S) (p : Perm (Fin n)) (h : Wins p S x) :
          Wins (swapRank x y p) S y := by
        refine ⟨ym,fun i im => ?_⟩; dsimp [swapRank]; rw [swap_apply_right]; apply h.2
        by_cases e : i=x <;> by_cases f : i=y <;> simp [swap_apply_def,e,f,xm,ym,im]
      apply card_bij' (fun p _ => swapRank a b p) (fun q _ => swapRank a b q)
      · intro p pm; obtain ⟨m,w⟩ := mem_filter.mp pm
        exact mem_filter.mpr ⟨(sym _ (sub am) _ (sub bm) _).1 m,trans _ _ am bm _ w⟩
      · intro p pm; obtain ⟨m,w⟩ := mem_filter.mp pm
        refine mem_filter.mpr ⟨(sym _ (sub am) _ (sub bm) _).1 m,?_⟩
        simpa [swapRank,swap_comm] using trans _ _ bm am _ w
      · intro p _; exact invol ..
      · intro p _; exact invol ..
    let winner (p : Perm (Fin n)) := (exists_min_image S (fun x => p x) ⟨a,am⟩).choose
    have win (p) : Wins p S (winner p) := (exists_min_image S (fun x => p x) ⟨a,am⟩).choose_spec
    have unique (p i) : winner p=i ↔ Wins p S i := by
      constructor; · rintro rfl; exact win _
      intro h; exact p.injective (le_antisymm ((win p).2 _ h.1) (h.2 _ (win _).1))
    have total := card_eq_sum_card_fiberwise (s:=P) (t:=S) (f:=winner) (fun p _ => (win p).1)
    have constant (i) (im : i ∈ S) : (P.filter (fun p => winner p=i)).card=(F a).card := by
      rw [show P.filter (fun p => winner p=i)=F i by ext; simp [F,unique]]; exact (equal _ im).symm
    rw [sum_congr rfl constant,sum_const,smul_eq_mul,mul_comm] at total; exact total.symm
  have go (s : List (Finset (Fin n) × Fin n)) (U : Finset (Fin n)) (P : Finset (Perm (Fin n)))
      (legal : Legal U s) (sym : ∀ x ∈ U,∀ y ∈ U,∀ p,p ∈ P ↔ swapRank x y p ∈ P) :
      (P.filter (fun p => ∀ v ∈ s,Wins p v.1 v.2)).card*
        (s.map (fun v => v.1.card)).prod=P.card := by
    induction s generalizing U P with
    | nil => simp
    | cons v s ih =>
      obtain ⟨S,a⟩ := v; obtain ⟨sub,am,tail⟩ := legal
      let P' := P.filter (fun p => Wins p S a)
      have sym' : ∀ x ∈ S.erase a,∀ y ∈ S.erase a,∀ p,p ∈ P' ↔ swapRank x y p ∈ P' := by
        intro x xm y ym p; obtain ⟨xa,xs⟩ := mem_erase.mp xm; obtain ⟨ya,ys⟩ := mem_erase.mp ym
        have stable (p : Perm (Fin n)) (w : Wins p S a) : Wins (swapRank x y p) S a := by
          refine ⟨am,fun i im => ?_⟩; change p (swap x y a) ≤ p (swap x y i)
          rw [swap_apply_of_ne_of_ne xa.symm ya.symm]; apply w.2
          by_cases e : i=x <;> by_cases f : i=y <;> simp [swap_apply_def,e,f,xs,ys,im]
        have eq : Wins p S a ↔ Wins (swapRank x y p) S a :=
          ⟨stable _,fun w => invol x y p ▸ stable _ w⟩
        simp only [P',mem_filter]
        exact and_congr (sym x (sub xs) y (sub ys) p) eq
      have rem :=  ih (S.erase a) P' tail sym'; have head := part U P S a sub am sym
      have same : P.filter (fun p => ∀ v ∈ (S,a)::s,Wins p v.1 v.2)=
          P'.filter (fun p => ∀ v ∈ s,Wins p v.1 v.2) := by ext; simp [P']; tauto
      rw [same,List.map_cons,List.prod_cons]; change _*(S.card*_)=_
      calc _ = ((P'.filter (fun p => ∀ v ∈ s,Wins p v.1 v.2)).card*
                  (List.map (fun v : Finset (Fin n) × Fin n => v.1.card) s).prod)*S.card := by ring
           _ = _ := by rw [rem]; exact head
  simpa [hit,Fintype.card_perm] using go trace univ univ valid (by simp)

end PriorityPeel
